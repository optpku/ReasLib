/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Sign.Basic
import ReasLib.Analysis.Polynomial.Sign
import ReasLib.RingTheory.Polynomial.PseudoDivision
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Multiset.DershowitzManna
import Mathlib.Order.Interval.Set.OrdConnectedComponent
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import ReasLib.Analysis.Polynomial.RootInsertion
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Hom.Set
public import ReasLib.Analysis.Polynomial.SignSpecialization
import ReasLib.Data.Sign.Certificate
import ReasLib.Order.CutProfile
import ReasLib.Topology.Order.Connected

/-!
# Sign control under real polynomial specialization

For a finite family of univariate polynomials with multivariate parameter coefficients,
finitely many polynomial tests on the parameters determine the ordered sign pattern.
Two parameter values with matching test signs give specialized families whose sign
vectors agree under an increasing order isomorphism of the real line. A coefficient-ring
formulation shows that matching signs on finitely many coefficients suffice for two
ring homomorphisms to the reals to realize the same sign vectors.
-/

public section

open SignType

/-- The signs realized in a nonempty open real interval are
determined by the signs of its endpoints. -/
private lemma exists_sign_eq_in_Ioo {a b c d x : ℝ} (hx : x ∈ Set.Ioo a b) (hcd : c < d)
    (hac : sign a = sign c) (hbd : sign b = sign d) :
    ∃ y ∈ Set.Ioo c d, sign x = sign y := by
  -- A negative (positive) sample requires a negative lower (positive upper) endpoint.
  rcases lt_trichotomy x 0 with hxneg | rfl | hxpos
  · have hc := sign_eq_neg_one_iff.mp (hac.symm.trans (sign_neg (hx.1.trans hxneg)))
    obtain ⟨y, hyc, hyd⟩ := exists_between (lt_min hcd hc)
    exact ⟨y, ⟨hyc, hyd.trans_le (min_le_left _ _)⟩,
      (sign_neg hxneg).trans (sign_neg (hyd.trans_le (min_le_right _ _))).symm⟩
  · have hc := sign_eq_neg_one_iff.mp (hac.symm.trans (sign_neg hx.1))
    have hd := sign_eq_one_iff.mp (hbd.symm.trans (sign_pos hx.2))
    exact ⟨0, ⟨hc, hd⟩, rfl⟩
  · have hd := sign_eq_one_iff.mp (hbd.symm.trans (sign_pos (hxpos.trans hx.2)))
    obtain ⟨y, hyc, hyd⟩ := exists_between (max_lt hcd hd)
    exact ⟨y, ⟨(le_max_left _ _).trans_lt hyc, hyd⟩,
      (sign_pos hxpos).trans (sign_pos ((le_max_right _ _).trans_lt hyc)).symm⟩

/-- For two polynomials with derivatives of the same nonzero sign
on two bounded cells, matching boundary signs imply matching realized interior signs. -/
private lemma Polynomial.exists_matchingSignInBoundedCell (p q : Polynomial ℝ)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (ha : sign (p.eval a) = sign (q.eval c)) (hb : sign (p.eval b) = sign (q.eval d))
    (hDerivative : ((∀ z ∈ Set.Ioo a b, 0 < p.derivative.eval z) ∧
      (∀ z ∈ Set.Ioo c d, 0 < q.derivative.eval z)) ∨
      ((∀ z ∈ Set.Ioo a b, p.derivative.eval z < 0) ∧
      (∀ z ∈ Set.Ioo c d, q.derivative.eval z < 0))) :
    ∀ x ∈ Set.Ioo a b, ∃ y ∈ Set.Ioo c d, sign (p.eval x) = sign (q.eval y) := by
  intro x hx
  have transfer {o : SignType} (ho : o ≠ 0)
      (hp : ∀ z ∈ Set.Ioo a b, sign (p.derivative.eval z) = o)
      (hq : ∀ z ∈ Set.Ioo c d, sign (q.derivative.eval z) = o) :=
    (Polynomial.exists_eval_sign_Ioo_congr hab hcd ha hb ho hp hq (sign (p.eval x))).mp
      ⟨x, hx, rfl⟩
  rcases hDerivative with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · obtain ⟨y, hy, hs⟩ := transfer (o := 1) (by decide)
      (fun z hz ↦ sign_pos (hp z hz)) (fun z hz ↦ sign_pos (hq z hz))
    exact ⟨y, hy, hs.symm⟩
  · obtain ⟨y, hy, hs⟩ := transfer (o := -1) (by decide)
      (fun z hz ↦ sign_neg (hp z hz)) (fun z hz ↦ sign_neg (hq z hz))
    exact ⟨y, hy, hs.symm⟩

/-- On the right tail the sign is the leading coefficient sign. -/
private lemma Polynomial.eventually_sign_eq_leadingCoeff (p : Polynomial ℝ) :
    ∀ᶠ x in Filter.atTop, sign (p.eval x) = sign p.leadingCoeff := by
  by_cases h : 0 < p.natDegree
  · exact Polynomial.eventually_sign_eval_atTop h
  · have hd := Nat.eq_zero_of_not_pos h
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd]
    simp

/-- On the left tail the sign is the leading coefficient sign
multiplied by `(-1) ^ p.natDegree`. -/
private lemma Polynomial.eventually_sign_eq_leadingCoeff_atBot (p : Polynomial ℝ) :
    ∀ᶠ x in Filter.atBot, sign (p.eval x) = sign p.leadingCoeff * (-1) ^ p.natDegree := by
  by_cases h : 0 < p.natDegree
  · simpa only [sign_mul, sign_pow, sign_neg (neg_one_lt_zero : (-1 : ℝ) < 0)] using
      Polynomial.eventually_sign_eval_atBot h
  · have hd := Nat.eq_zero_of_not_pos h
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd]
    simp

/-- On two right-unbounded cells, boundary and eventual sign
agreement determine the same interior signs when the derivatives have matching strict signs. -/
private lemma Polynomial.exists_matchingSignInRightCell (p q : Polynomial ℝ) {a b : ℝ}
    (hBoundary : sign (p.eval a) = sign (q.eval b))
    (hTail : sign p.leadingCoeff = sign q.leadingCoeff)
    (hDerivative : ((∀ z ∈ Set.Ioi a, 0 < p.derivative.eval z) ∧
      (∀ z ∈ Set.Ioi b, 0 < q.derivative.eval z)) ∨
      ((∀ z ∈ Set.Ioi a, p.derivative.eval z < 0) ∧
      (∀ z ∈ Set.Ioi b, q.derivative.eval z < 0))) :
    ∀ x ∈ Set.Ioi a, ∃ y ∈ Set.Ioi b, sign (p.eval x) = sign (q.eval y) := by
  -- Cap both tails at finite points past their respective last sign changes.
  intro x hx
  obtain ⟨c, hc, hcp⟩ := ((Filter.eventually_gt_atTop x).and
    p.eventually_sign_eq_leadingCoeff).exists
  obtain ⟨d, hd, hdq⟩ := ((Filter.eventually_gt_atTop b).and
    q.eventually_sign_eq_leadingCoeff).exists
  have hDeriv : ((∀ z ∈ Set.Ioo a c, 0 < p.derivative.eval z) ∧
      (∀ z ∈ Set.Ioo b d, 0 < q.derivative.eval z)) ∨
      ((∀ z ∈ Set.Ioo a c, p.derivative.eval z < 0) ∧
      (∀ z ∈ Set.Ioo b d, q.derivative.eval z < 0)) :=
    hDerivative.imp (fun h ↦ ⟨fun z hz ↦ h.1 z hz.1, fun z hz ↦ h.2 z hz.1⟩)
      (fun h ↦ ⟨fun z hz ↦ h.1 z hz.1, fun z hz ↦ h.2 z hz.1⟩)
  obtain ⟨y, hy, hs⟩ := p.exists_matchingSignInBoundedCell q (hx.trans hc) hd hBoundary
    (hcp.trans (hTail.trans hdq.symm)) hDeriv x ⟨hx, hc⟩
  exact ⟨y, hy.1, hs⟩

/-- On two left-unbounded cells, boundary and eventual sign
agreement determine the same interior signs when the derivatives have matching strict signs. -/
private lemma Polynomial.exists_matchingSignInLeftCell (p q : Polynomial ℝ) {a b : ℝ}
    (hBoundary : sign (p.eval a) = sign (q.eval b))
    (hTail : sign p.leadingCoeff * (-1) ^ p.natDegree = sign q.leadingCoeff * (-1) ^ q.natDegree)
    (hDerivative : ((∀ z ∈ Set.Iio a, 0 < p.derivative.eval z) ∧
      (∀ z ∈ Set.Iio b, 0 < q.derivative.eval z)) ∨
      ((∀ z ∈ Set.Iio a, p.derivative.eval z < 0) ∧
      (∀ z ∈ Set.Iio b, q.derivative.eval z < 0))) :
    ∀ x ∈ Set.Iio a, ∃ y ∈ Set.Iio b, sign (p.eval x) = sign (q.eval y) := by
  -- Cap both tails at finite points beyond which their signs have stabilized.
  intro x hx
  obtain ⟨c, hc, hcp⟩ := ((Filter.eventually_lt_atBot x).and
    p.eventually_sign_eq_leadingCoeff_atBot).exists
  obtain ⟨d, hd, hdq⟩ := ((Filter.eventually_lt_atBot b).and
    q.eventually_sign_eq_leadingCoeff_atBot).exists
  have hDeriv : ((∀ z ∈ Set.Ioo c a, 0 < p.derivative.eval z) ∧
      (∀ z ∈ Set.Ioo d b, 0 < q.derivative.eval z)) ∨
      ((∀ z ∈ Set.Ioo c a, p.derivative.eval z < 0) ∧
      (∀ z ∈ Set.Ioo d b, q.derivative.eval z < 0)) :=
    hDerivative.imp (fun h ↦ ⟨fun z hz ↦ h.1 z hz.2, fun z hz ↦ h.2 z hz.2⟩)
      (fun h ↦ ⟨fun z hz ↦ h.1 z hz.2, fun z hz ↦ h.2 z hz.2⟩)
  obtain ⟨y, hy, hs⟩ := p.exists_matchingSignInBoundedCell q (hc.trans hx) hd
    (hcp.trans (hTail.trans hdq.symm)) hBoundary hDeriv x ⟨hc, hx⟩
  exact ⟨y, hy.2, hs⟩

/-- With matching eventual signs and strict derivative signs on
the whole line, two polynomials realize the same signs. -/
private lemma Polynomial.exists_matchingSignOnLine (p q : Polynomial ℝ)
    (hLeft : sign p.leadingCoeff * (-1) ^ p.natDegree = sign q.leadingCoeff * (-1) ^ q.natDegree)
    (hRight : sign p.leadingCoeff = sign q.leadingCoeff)
    (hDerivative : ((∀ z, 0 < p.derivative.eval z) ∧ (∀ z, 0 < q.derivative.eval z)) ∨
      ((∀ z, p.derivative.eval z < 0) ∧ (∀ z, q.derivative.eval z < 0))) :
    ∀ x, ∃ y, sign (p.eval x) = sign (q.eval y) := by
  -- With no cuts, use finite endpoints on both tails of each polynomial.
  intro x
  obtain ⟨a, ha, hap⟩ := ((Filter.eventually_lt_atBot x).and
    p.eventually_sign_eq_leadingCoeff_atBot).exists
  obtain ⟨b, hb, hbp⟩ := ((Filter.eventually_gt_atTop x).and
    p.eventually_sign_eq_leadingCoeff).exists
  obtain ⟨c, hc, hcq⟩ := ((Filter.eventually_lt_atBot (0 : ℝ)).and
    q.eventually_sign_eq_leadingCoeff_atBot).exists
  obtain ⟨d, hd, hdq⟩ := ((Filter.eventually_gt_atTop (0 : ℝ)).and
    q.eventually_sign_eq_leadingCoeff).exists
  have hDeriv : ((∀ z ∈ Set.Ioo a b, 0 < p.derivative.eval z) ∧
      (∀ z ∈ Set.Ioo c d, 0 < q.derivative.eval z)) ∨
      ((∀ z ∈ Set.Ioo a b, p.derivative.eval z < 0) ∧
      (∀ z ∈ Set.Ioo c d, q.derivative.eval z < 0)) :=
    hDerivative.imp (fun h ↦ ⟨fun z _ ↦ h.1 z, fun z _ ↦ h.2 z⟩)
      (fun h ↦ ⟨fun z _ ↦ h.1 z, fun z _ ↦ h.2 z⟩)
  obtain ⟨y, _, hs⟩ := p.exists_matchingSignInBoundedCell q (ha.trans hb) (hc.trans hd)
    (hap.trans (hLeft.trans hcq.symm)) (hbp.trans (hRight.trans hdq.symm)) hDeriv x ⟨ha, hb⟩
  exact ⟨y, hs⟩

/-- A real polynomial is of constant sign on any order-connected
region on which it has no roots. -/
private lemma Polynomial.sign_eval_eq_on_rootFree {S : Set ℝ} (p : Polynomial ℝ)
    (hS : Set.OrdConnected S) (hRoots : ∀ z ∈ S, p.eval z ≠ 0)
    {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) : sign (p.eval x) = sign (p.eval y) := by
  -- If two values straddle zero, the intermediate value theorem finds a root between them.
  have noZeroBetween (hz : 0 ∈ Set.uIcc (p.eval x) (p.eval y)) : False := by
    obtain ⟨z, hzS, hZero⟩ := intermediate_value_uIcc p.differentiable.continuous.continuousOn hz
    exact hRoots z (hS.uIcc_subset hx hy hzS) hZero
  rcases lt_or_gt_of_ne (hRoots x hx) with hxn | hxp
  · refine (sign_neg hxn).trans (sign_neg (lt_of_not_ge (fun hyp ↦ ?_))).symm
    exact noZeroBetween (Set.mem_uIcc_of_le hxn.le hyp)
  · refine (sign_pos hxp).trans (sign_pos (lt_of_not_ge (fun hyn ↦ ?_))).symm
    exact noZeroBetween (Set.mem_uIcc_of_ge hyn hxp.le)

/-- A sign-preserving remainder can be chosen with symbolic
degree less than the selected specialized degree of its divisor. -/
private lemma Polynomial.exists_boundedSignPreservingRemainder {R : Type*} [CommRing R]
    (dividend divisor : Polynomial R) (d : ℕ) (hd : 0 < d) :
    ∃ remainder : Polynomial R, remainder.natDegree < d ∧ ∀ f : R →+* ℝ,
      (divisor.map f).natDegree = d → ∀ x : ℝ, (divisor.map f).eval x = 0 →
        sign ((remainder.map f).eval x) = sign ((dividend.map f).eval x) := by
  classical
  -- Discard coefficients that vanish after every specialization on the chosen branch.
  obtain ⟨raw, hRaw⟩ := divisor.exists_signPreservingRemainder d hd dividend dividend.natDegree
  let remainder := Polynomial.ofFn d (fun i ↦ raw.coeff i)
  refine ⟨remainder, Polynomial.ofFn_natDegree_lt hd _, fun f hDegree x hx ↦ ?_⟩
  obtain ⟨hSmall, hSign⟩ := hRaw f hDegree Polynomial.natDegree_map_le
  have hMap : remainder.map f = raw.map f := by
    ext j
    simp only [Polynomial.coeff_map, remainder]
    by_cases hj : j < d
    · rw [Polynomial.ofFn_coeff_eq_val_of_lt _ hj]
    · rw [Polynomial.ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt hj), map_zero]
      have hz : (raw.map f).coeff j = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (hSmall.trans_le (le_of_not_gt hj))
      rwa [Polynomial.coeff_map, eq_comm] at hz
  rw [hMap]
  exact hSign x hx

/-- A divisor belongs to a finite family of no larger degree
closed under taking sign-preserving remainders of a fixed dividend after specialization. -/
private lemma Polynomial.exists_remainderClosedFamily {R : Type*} [CommRing R]
    (dividend divisor : Polynomial R) (n : ℕ) (hDivisor : divisor.natDegree ≤ n) :
    ∃ family : Finset (Polynomial R), divisor ∈ family ∧
      (∀ p ∈ family, p.natDegree ≤ n) ∧
      ∀ p ∈ family, ∀ d, 0 < d → d ≤ p.natDegree →
        ∃ q ∈ family, q.natDegree < d ∧ ∀ f : R →+* ℝ,
          (p.map f).natDegree = d → ∀ x : ℝ, (p.map f).eval x = 0 →
          sign ((q.map f).eval x) = sign ((dividend.map f).eval x) := by
  classical
  -- Include one subtree for every possible positive degree of the specialized divisor.
  induction n generalizing divisor with
  | zero =>
    refine ⟨{divisor}, Finset.mem_singleton_self _, ?_, ?_⟩
    · simpa only [Finset.mem_singleton, forall_eq] using hDivisor
    · intro p hp d hPos hLe
      obtain rfl := Finset.mem_singleton.mp hp
      exact (not_lt_of_ge (hLe.trans hDivisor) hPos).elim
  | succ n ih =>
    choose rem hSmall hRem using fun k : Fin (n + 1) ↦
      dividend.exists_boundedSignPreservingRemainder divisor (k.val + 1) (Nat.succ_pos _)
    choose children hMem hDegree hClosed using fun k : Fin (n + 1) ↦
      ih (rem k) ((Nat.le_of_lt_succ (hSmall k)).trans (Nat.le_of_lt_succ k.isLt))
    let allChildren := Finset.univ.biUnion children
    refine ⟨insert divisor allChildren, Finset.mem_insert_self _ _, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact hDivisor
      · obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hp
        exact (hDegree k p hk).trans (Nat.le_succ _)
    · intro p hp d hPos hLe
      rcases Finset.mem_insert.mp hp with rfl | hp
      · have hd : d ≤ n + 1 := hLe.trans hDivisor
        have hk : d - 1 < n + 1 := by omega
        let k : Fin (n + 1) := ⟨d - 1, hk⟩
        have he : k.val + 1 = d := Nat.sub_add_cancel hPos
        refine ⟨rem k, Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hMem k⟩), ?_, ?_⟩
        · exact (hSmall k).trans_le he.le
        · intro f hf
          exact hRem k f (hf.trans he.symm)
      · obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hp
        obtain ⟨q, hq, hqDegree, hqSign⟩ := hClosed k p hk d hPos hLe
        exact ⟨q, Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hq⟩), hqDegree, hqSign⟩

/-- Delete one positive-degree polynomial from a finite family
of at most that degree, and adjoin its derivative and sign-preserving remainders.
Every added polynomial has strictly smaller symbolic degree than the deleted polynomial. -/
private lemma Polynomial.exists_signTableAuxiliaries {R : Type*} [CommRing R]
    (dividend : Polynomial R) (hPos : 0 < dividend.natDegree)
    (remaining : Finset (Polynomial R)) (hDeg : ∀ p ∈ remaining, p.natDegree ≤ dividend.natDegree) :
    ∃ added : Finset (Polynomial R), dividend.derivative ∈ added ∧
      (∀ p ∈ added, p.natDegree < dividend.natDegree) ∧
      ∀ p, p ∈ remaining ∨ p ∈ added → ∀ d, 0 < d → d ≤ p.natDegree →
        ∃ q ∈ added, q.natDegree < d ∧ ∀ f : R →+* ℝ,
          (p.map f).natDegree = d → ∀ x : ℝ, (p.map f).eval x = 0 →
          sign ((q.map f).eval x) = sign ((dividend.map f).eval x) := by
  classical
  -- For each retained column, adjoin a subtree for every possible remainder;
  -- the derivative contributes its own subtree.
  let Small := {q : Polynomial R // q.natDegree < dividend.natDegree}
  choose family hIn hBound hClosed using fun q : Small ↦
    dividend.exists_remainderClosedFamily q.val q.val.natDegree le_rfl
  let tested := insert dividend.derivative remaining
  have subBound (p : tested) : p.val.natDegree ≤ dividend.natDegree := by
    rcases Finset.mem_insert.mp p.property with hp | hp
    · rw [hp]
      exact (Polynomial.natDegree_derivative_lt hPos.ne').le
    · exact hDeg _ hp
  let Degrees (p : tested) := Fin p.val.natDegree
  choose rem hSmall hRem using fun (p : tested) (d : Degrees p) ↦
    dividend.exists_boundedSignPreservingRemainder p.val (d.val + 1) (Nat.succ_pos _)
  let der : Small := ⟨dividend.derivative, Polynomial.natDegree_derivative_lt hPos.ne'⟩
  let seed (p : tested) (d : Degrees p) : Small :=
    ⟨rem p d, (hSmall p d).trans_le ((Nat.succ_le_of_lt d.isLt).trans (subBound p))⟩
  let branches := insert der (Finset.univ.image (fun k : Σ p, Degrees p ↦ seed k.1 k.2))
  have hSeed (p : tested) (d : Degrees p) : seed p d ∈ branches :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨p, d⟩, Finset.mem_univ _, rfl⟩)
  refine ⟨branches.biUnion family,
    Finset.mem_biUnion.mpr ⟨der, Finset.mem_insert_self _ _, hIn der⟩, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hp
    exact (hBound q p hq).trans_lt q.property
  · intro p hp d hPosd hd
    rcases hp with hp | hp
    · let p' : tested := ⟨p, Finset.mem_insert_of_mem hp⟩
      have hk : d - 1 < p.natDegree := by omega
      let k : Degrees p' := ⟨d - 1, hk⟩
      have he : k.val + 1 = d := Nat.sub_add_cancel hPosd
      refine ⟨rem p' k, Finset.mem_biUnion.mpr ⟨seed p' k, hSeed p' k, hIn (seed p' k)⟩,
        (hSmall p' k).trans_le he.le, ?_⟩
      intro f hf
      exact hRem p' k f (hf.trans he.symm)
    · obtain ⟨s, hs, hp⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨q, hq, hqDeg, hqSign⟩ := hClosed s p hp d hPosd hd
      exact ⟨q, Finset.mem_biUnion.mpr ⟨s, hs, hq⟩, hqDeg, hqSign⟩

/-- Two points are in the same gap precisely when they lie on the
same strict side of every cut. -/
private lemma Finset.mem_ordConnectedComponent_compl_iff {A : Finset ℝ} {x y : ℝ}
    (hx : x ∉ A) :
    y ∈ Set.ordConnectedComponent (↑A : Set ℝ)ᶜ x ↔
      (∀ a ∈ A, a < x → a < y) ∧ (∀ b ∈ A, x < b → y < b) := by
  -- A cut separates the two points exactly when it belongs to their closed interval.
  rw [Set.mem_ordConnectedComponent]
  constructor
  · intro h
    exact ⟨fun a ha hax ↦ lt_of_not_ge fun hya ↦ h (Set.mem_uIcc_of_ge hya hax.le) ha,
      fun b hb hxb ↦ lt_of_not_ge fun hby ↦ h (Set.mem_uIcc_of_le hxb.le hby) hb⟩
  · rintro ⟨hl, hr⟩ c hc hcut
    have hne : c ≠ x := fun h ↦ hx (h ▸ hcut)
    rcases lt_or_gt_of_ne hne with hcx | hxc
    · exact (lt_min hcx (hl c hcut hcx)).not_ge hc.1
    · exact (max_lt hxc (hr c hcut hxc)).not_ge hc.2

/-- A gap of a finite cut set is the interval bounded by the
nearest cut on each side that has one. -/
private lemma Finset.ordConnectedComponentCompl_eq_intervals {A : Finset ℝ} {x : ℝ}
    (hx : x ∉ A) :
    let C := Set.ordConnectedComponent (↑A : Set ℝ)ᶜ x
    (∃ a ∈ A, ∃ b ∈ A, a < x ∧ x < b ∧ C = Set.Ioo a b) ∨
    (∃ a ∈ A, C = Set.Ioi a) ∨ (∃ b ∈ A, C = Set.Iio b) ∨ C = Set.univ := by
  -- On a given side, the nearest cut implies all other inequalities on that side.
  have left {a : ℝ} (ha : a ∈ A) (hax : a < x) (hmax : ∀ c ∈ A, c < x → c ≤ a)
      (y : ℝ) : (∀ c ∈ A, c < x → c < y) ↔ a < y :=
    ⟨fun h ↦ h a ha hax, fun h c hc hcx ↦ (hmax c hc hcx).trans_lt h⟩
  have right {b : ℝ} (hb : b ∈ A) (hxb : x < b) (hmin : ∀ c ∈ A, x < c → b ≤ c)
      (y : ℝ) : (∀ c ∈ A, x < c → y < c) ↔ y < b :=
    ⟨fun h ↦ h b hb hxb, fun h c hc hxc ↦ h.trans_le (hmin c hc hxc)⟩
  by_cases hl : ∃ a ∈ A, a < x
  · obtain ⟨a, ha, hax, hmax⟩ := Finset.exists_next_left hl
    by_cases hr : ∃ b ∈ A, x < b
    · obtain ⟨b, hb, hxb, hmin⟩ := Finset.exists_next_right hr
      refine Or.inl ⟨a, ha, b, hb, hax, hxb, ?_⟩
      ext y
      rw [Finset.mem_ordConnectedComponent_compl_iff hx, left ha hax hmax,
        right hb hxb hmin, Set.mem_Ioo]
    · refine Or.inr (Or.inl ⟨a, ha, ?_⟩)
      ext y
      have h : ∀ b ∈ A, x < b → y < b := fun b hb hxb ↦ (hr ⟨b, hb, hxb⟩).elim
      rw [Finset.mem_ordConnectedComponent_compl_iff hx, left ha hax hmax, Set.mem_Ioi]
      exact ⟨And.left, fun hy ↦ ⟨hy, h⟩⟩
  · by_cases hr : ∃ b ∈ A, x < b
    · obtain ⟨b, hb, hxb, hmin⟩ := Finset.exists_next_right hr
      refine Or.inr (Or.inr (Or.inl ⟨b, hb, ?_⟩))
      ext y
      have h : ∀ a ∈ A, a < x → a < y := fun a ha hax ↦ (hl ⟨a, ha, hax⟩).elim
      rw [Finset.mem_ordConnectedComponent_compl_iff hx, right hb hxb hmin, Set.mem_Iio]
      exact ⟨And.right, fun hy ↦ ⟨h, hy⟩⟩
    · refine Or.inr (Or.inr (Or.inr ?_))
      ext y
      rw [Finset.mem_ordConnectedComponent_compl_iff hx]
      exact ⟨fun _ ↦ Set.mem_univ y, fun _ ↦
        ⟨fun a ha hax ↦ (hl ⟨a, ha, hax⟩).elim, fun b hb hxb ↦ (hr ⟨b, hb, hxb⟩).elim⟩⟩

/-- Order isomorphisms agreeing on the cuts send each gap to the
same interval. -/
private lemma Finset.imageOrdConnectedComponentCompl_eq_of_eqOn {A : Finset ℝ} {x : ℝ}
    (hx : x ∉ A) {E e : ℝ ≃o ℝ} (he : Set.EqOn E e (↑A : Set ℝ)) :
    E '' Set.ordConnectedComponent (↑A : Set ℝ)ᶜ x =
      e '' Set.ordConnectedComponent (↑A : Set ℝ)ᶜ x := by
  -- Only the images of the bounding cuts matter.
  rcases Finset.ordConnectedComponentCompl_eq_intervals hx with
    ⟨a, ha, b, hb, _, _, hC⟩ | ⟨a, ha, hC⟩ | ⟨b, hb, hC⟩ | hC
  · rw [hC, E.image_Ioo, e.image_Ioo, he ha, he hb]
  · rw [hC, E.image_Ioi, e.image_Ioi, he ha]
  · rw [hC, E.image_Iio, e.image_Iio, he hb]
  · rw [hC, Set.image_univ_of_surjective E.surjective, Set.image_univ_of_surjective e.surjective]

/-- A move to the right inside an open bounded interval extends to
an order automorphism of ℝ fixing its complement. -/
private lemma OrderIso.exists_movePointRightInIoo {l r x y : ℝ}
    (hx : x ∈ Set.Ioo l r) (hy : y ∈ Set.Ioo l r) (hxy : x ≤ y) :
    ∃ φ : ℝ ≃o ℝ, φ x = y ∧ Set.EqOn φ id (Set.Ioo l r)ᶜ := by
  -- The two positive-slope lines meet at (x, y) and cross the identity at l and r.
  let m := (y - l) / (x - l)
  let n := (r - y) / (r - x)
  let left (t : ℝ) := (t - l) * m + l
  let right (t : ℝ) := (t - r) * n + r
  let move (t : ℝ) := max t (min (left t) (right t))
  have hxL : 0 < x - l := sub_pos.mpr hx.1
  have hxR : 0 < r - x := sub_pos.mpr hx.2
  have hm : 1 ≤ m := by
    refine (le_div_iff₀ hxL).2 ?_
    simpa only [one_mul, sub_le_sub_iff_right] using hxy
  have hn : n ≤ 1 := by
    refine (div_le_iff₀ hxR).2 ?_
    simpa only [one_mul, sub_le_sub_iff_left] using hxy
  have hmPos : 0 < m := zero_lt_one.trans_le hm
  have hnPos : 0 < n := div_pos (sub_pos.mpr hy.2) hxR
  have hleft : left x = y := by
    dsimp only [left, m]
    field_simp [hxL.ne']
    exact sub_add_cancel y l
  have hright : right x = y := by
    dsimp only [right, n]
    field_simp [hxR.ne']
    ring
  have hmove : move x = y := by
    simp only [move, hleft, hright, min_self, max_eq_right hxy]
  have fixed {t : ℝ} (ht : t ∉ Set.Ioo l r) : move t = t := by
    -- Outside the interval one of the affine branches is below the identity.
    by_cases htl : t ≤ l
    · have h : left t ≤ t := by
        dsimp only [left]
        simpa only [mul_one, sub_add_cancel] using
          add_le_add_left (mul_le_mul_of_nonpos_left hm (sub_nonpos.mpr htl)) l
      exact max_eq_left ((min_le_left _ _).trans h)
    · have hrt : r ≤ t := le_of_not_gt fun htr ↦ ht ⟨lt_of_not_ge htl, htr⟩
      have h : right t ≤ t := by
        dsimp only [right]
        simpa only [mul_one, sub_add_cancel] using
          add_le_add_left (mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr hrt)) r
      exact max_eq_left ((min_le_right _ _).trans h)
  -- Min and max preserve strict increase here; continuity fills the interval between
  -- the fixed endpoints, giving surjectivity.
  have hmono : StrictMono move := by
    intro s t hst
    have hl : left s < left t :=
      add_lt_add_left (mul_lt_mul_of_pos_right (sub_lt_sub_right hst l) hmPos) l
    have hr : right s < right t :=
      add_lt_add_left (mul_lt_mul_of_pos_right (sub_lt_sub_right hst r) hnPos) r
    have hmin := lt_min ((min_le_left (left s) (right s)).trans_lt hl)
      ((min_le_right (left s) (right s)).trans_lt hr)
    exact max_lt (hst.trans_le (le_max_left _ _)) (hmin.trans_le (le_max_right _ _))
  have hcont : Continuous move := by
    dsimp only [move, left, right]
    fun_prop
  have hsurj : Function.Surjective move := by
    intro t
    by_cases ht : t ∈ Set.Ioo l r
    · have hl : move l = l := fixed fun h ↦ lt_irrefl l h.1
      have hr : move r = r := fixed fun h ↦ lt_irrefl r h.2
      have ht' : t ∈ Set.Icc (move l) (move r) := by
        rw [hl, hr]
        exact ⟨ht.1.le, ht.2.le⟩
      obtain ⟨s, _, hs⟩ := intermediate_value_Icc (hx.1.trans hx.2).le hcont.continuousOn ht'
      exact ⟨s, hs⟩
    · exact ⟨t, fixed ht⟩
  exact ⟨OrderIso.ofSurjective (OrderEmbedding.ofStrictMono move hmono) hsurj,
    hmove, fun _ ht ↦ fixed ht⟩

/-- Any point inside a bounded open interval can be moved to any
other by an order automorphism fixing the complement. -/
private lemma OrderIso.exists_movePointInIoo {l r x y : ℝ}
    (hx : x ∈ Set.Ioo l r) (hy : y ∈ Set.Ioo l r) :
    ∃ φ : ℝ ≃o ℝ, φ x = y ∧ Set.EqOn φ id (Set.Ioo l r)ᶜ := by
  -- Invert a rightward move when the desired direction is leftward.
  rcases le_total x y with h | h
  · exact OrderIso.exists_movePointRightInIoo hx hy h
  · obtain ⟨φ, hφ, hfixed⟩ := OrderIso.exists_movePointRightInIoo hy hx h
    refine ⟨φ.symm, φ.symm_apply_eq.mpr hφ.symm, fun t ht ↦ ?_⟩
    exact φ.symm_apply_eq.mpr (hfixed ht).symm

/-- Two points in an open order-connected set lie inside a bounded
open interval contained in that set. -/
private lemma IsOpen.exists_Ioo_cover_pair {S : Set ℝ} (hS : IsOpen S)
    (hOrd : Set.OrdConnected S) {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    ∃ l r, x ∈ Set.Ioo l r ∧ y ∈ Set.Ioo l r ∧ Set.Ioo l r ⊆ S := by
  -- Choose interior bounds outside the smaller and larger of the two points.
  have hMin : min x y ∈ S := (min_choice x y).elim (·.symm ▸ hx) (·.symm ▸ hy)
  have hMax : max x y ∈ S := (max_choice x y).elim (·.symm ▸ hx) (·.symm ▸ hy)
  obtain ⟨a, _, ha, hsub₁⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hS.mem_nhds hMin)
  obtain ⟨_, b, hb, hsub₂⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hS.mem_nhds hMax)
  obtain ⟨l, hal, hl⟩ := exists_between ha.1
  obtain ⟨r, hr, hrb⟩ := exists_between hb.2
  refine ⟨l, r, ⟨hl.trans_le (min_le_left _ _), (le_max_left _ _).trans_lt hr⟩,
    ⟨hl.trans_le (min_le_right _ _), (le_max_right _ _).trans_lt hr⟩, ?_⟩
  exact Set.Ioo_subset_Icc_self.trans
    (hOrd.out (hsub₁ ⟨hal, hl.trans ha.2⟩) (hsub₂ ⟨hb.1.trans hr, hrb⟩))

/-- At most one point per gap of `A` can be moved independently
within its corresponding image gap while retaining the prescribed images of `A`. -/
private lemma Finset.exists_alignPointsInGaps (A T : Finset ℝ) (e : ℝ ≃o ℝ) (v : ℝ → ℝ)
    (hOutside : ∀ x ∈ T, x ∉ A)
    (hImage : ∀ x ∈ T, v x ∈ e '' Set.ordConnectedComponent (↑A : Set ℝ)ᶜ x)
    (hUnique : ∀ x ∈ T, ∀ z ∈ T,
      z ∈ Set.ordConnectedComponent (↑A : Set ℝ)ᶜ x → z = x) :
    ∃ E : ℝ ≃o ℝ, Set.EqOn E e (↑A : Set ℝ) ∧ Set.EqOn E v (↑T : Set ℝ) := by
  classical
  -- Each move is supported in one gap, so it preserves all earlier matches.
  suffices ∀ S : Finset ℝ, S ⊆ T →
      ∃ E : ℝ ≃o ℝ, Set.EqOn E e (↑A : Set ℝ) ∧ Set.EqOn E v (↑S : Set ℝ) from this T subset_rfl
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨e, fun _ _ ↦ rfl, fun _ hz ↦ (Finset.notMem_empty _ hz).elim⟩
  | insert x S hx ih =>
    intro hST
    have hxT := hST (Finset.mem_insert_self x S)
    have hsub : S ⊆ T := fun _ hz ↦ hST (Finset.mem_insert_of_mem hz)
    obtain ⟨E, hEA, hES⟩ := ih hsub
    let C := Set.ordConnectedComponent (↑A : Set ℝ)ᶜ x
    have hxA := hOutside x hxT
    have hxC : x ∈ C := Set.self_mem_ordConnectedComponent.mpr hxA
    have hOpen : IsOpen C := by
      dsimp only [C]
      rcases Finset.ordConnectedComponentCompl_eq_intervals hxA with
        ⟨_, _, _, _, _, _, hC⟩ | ⟨_, _, hC⟩ | ⟨_, _, hC⟩ | hC
      · exact hC.symm ▸ isOpen_Ioo
      · exact hC.symm ▸ isOpen_Ioi
      · exact hC.symm ▸ isOpen_Iio
      · exact hC.symm ▸ isOpen_univ
    have hEq : E '' C = e '' C := Finset.imageOrdConnectedComponentCompl_eq_of_eqOn hxA hEA
    have hv : v x ∈ E '' C := hEq.symm ▸ hImage x hxT
    have hOpenImage : IsOpen (E '' C) := E.toHomeomorph.isOpenMap C hOpen
    obtain ⟨l, r, hxI, hvI, hI⟩ := hOpenImage.exists_Ioo_cover_pair (Set.ordConnected_image E)
      (Set.mem_image_of_mem E hxC) hv
    obtain ⟨φ, hφ, hfixed⟩ := OrderIso.exists_movePointInIoo hxI hvI
    have unaltered {z : ℝ} (hz : z ∉ C) : φ (E z) = E z := by
      refine hfixed (fun hzI ↦ ?_)
      obtain ⟨w, hw, heq⟩ := hI hzI
      exact hz (E.injective heq ▸ hw)
    refine ⟨E.trans φ, ?_, ?_⟩
    · intro z hz
      exact (unaltered fun hzC ↦ Set.ordConnectedComponent_subset hzC hz).trans (hEA hz)
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzS
      · exact hφ
      · have hzC : z ∉ C := fun h ↦ hx (hUnique x hxT z (hsub hzS) h ▸ hzS)
        exact (unaltered hzC).trans (hES hzS)

/-- A polynomial of degree zero evaluates to its constant coefficient. -/
private lemma Polynomial.eval_eq_coeff_zero_of_natDegree_eq_zero (p : Polynomial ℝ)
    (hp : p.natDegree = 0) (z : ℝ) : p.eval z = p.coeff 0 := by
  -- Evaluate the canonical constant-polynomial representation at z.
  calc
    p.eval z = (Polynomial.C (p.coeff 0)).eval z :=
      congrArg (Polynomial.eval z) (Polynomial.eq_C_of_natDegree_eq_zero hp)
    _ = p.coeff 0 := Polynomial.eval_C

/-- Nonvanishing, aligned derivative signs on a gap give the same
strict derivative direction on the gap and its image. -/
private lemma Polynomial.sameDerivativeDirectionOnGap (p q : Polynomial ℝ) {A : Finset ℝ}
    (e : ℝ ≃o ℝ) {x : ℝ} (hx : x ∉ A)
    (hNoRoot : ∀ z ∈ Set.ordConnectedComponent (↑A : Set ℝ)ᶜ x, p.derivative.eval z ≠ 0)
    (hAlign : ∀ z, sign (p.derivative.eval z) = sign (q.derivative.eval (e z))) :
    let C := Set.ordConnectedComponent (↑A : Set ℝ)ᶜ x
    ((∀ z ∈ C, 0 < p.derivative.eval z) ∧ (∀ z ∈ e '' C, 0 < q.derivative.eval z)) ∨
      ((∀ z ∈ C, p.derivative.eval z < 0) ∧ (∀ z ∈ e '' C, q.derivative.eval z < 0)) := by
  -- Read the common derivative sign from the source point and transport it via e.
  let C := Set.ordConnectedComponent (↑A : Set ℝ)ᶜ x
  have hxC : x ∈ C := Set.self_mem_ordConnectedComponent.mpr hx
  have hs {z : ℝ} (hz : z ∈ C) : sign (p.derivative.eval z) = sign (p.derivative.eval x) :=
    p.derivative.sign_eval_eq_on_rootFree inferInstance hNoRoot hz hxC
  rcases lt_or_gt_of_ne (hNoRoot x hxC) with hn | hp
  · refine Or.inr ⟨fun z hz ↦ sign_eq_neg_one_iff.mp ((hs hz).trans (sign_neg hn)), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact sign_eq_neg_one_iff.mp ((hAlign z).symm.trans ((hs hz).trans (sign_neg hn)))
  · refine Or.inl ⟨fun z hz ↦ sign_eq_one_iff.mp ((hs hz).trans (sign_pos hp)), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact sign_eq_one_iff.mp ((hAlign z).symm.trans ((hs hz).trans (sign_pos hp)))

/-- The sign realized by a polynomial at any point of a gap is
realized on the image gap when the boundary, tail and derivative signs match. -/
private lemma Polynomial.exists_matchingSignInGap (p q : Polynomial ℝ) {A : Finset ℝ}
    (e : ℝ ≃o ℝ) {x : ℝ} (hx : x ∉ A)
    (hCuts : ∀ z ∈ A, sign (p.eval z) = sign (q.eval (e z)))
    (hLeft : sign p.leadingCoeff * (-1) ^ p.natDegree = sign q.leadingCoeff * (-1) ^ q.natDegree)
    (hRight : sign p.leadingCoeff = sign q.leadingCoeff)
    (hDerivative : let C := Set.ordConnectedComponent (↑A : Set ℝ)ᶜ x
      ((∀ z ∈ C, 0 < p.derivative.eval z) ∧ (∀ z ∈ e '' C, 0 < q.derivative.eval z)) ∨
        ((∀ z ∈ C, p.derivative.eval z < 0) ∧ (∀ z ∈ e '' C, q.derivative.eval z < 0))) :
    let C := Set.ordConnectedComponent (↑A : Set ℝ)ᶜ x
    (∀ t ∈ C, ∃ s ∈ e '' C, sign (p.eval t) = sign (q.eval s)) ∧
      (∀ s ∈ e '' C, ∃ t ∈ C, sign (q.eval s) = sign (p.eval t)) := by
  -- Each interval shape has its own transfer theorem, which works in both directions.
  dsimp only at hDerivative ⊢
  rcases Finset.ordConnectedComponentCompl_eq_intervals hx with
    ⟨a, ha, b, hb, hax, hxb, hC⟩ | ⟨a, ha, hC⟩ | ⟨b, hb, hC⟩ | hC
  · rw [hC, e.image_Ioo] at hDerivative ⊢
    have hab := hax.trans hxb
    have he := e.strictMono hab
    exact ⟨p.exists_matchingSignInBoundedCell q hab he (hCuts a ha) (hCuts b hb) hDerivative,
      q.exists_matchingSignInBoundedCell p he hab (hCuts a ha).symm (hCuts b hb).symm
        (hDerivative.imp And.symm And.symm)⟩
  · rw [hC, e.image_Ioi] at hDerivative ⊢
    exact ⟨p.exists_matchingSignInRightCell q (hCuts a ha) hRight hDerivative,
      q.exists_matchingSignInRightCell p (hCuts a ha).symm hRight.symm
        (hDerivative.imp And.symm And.symm)⟩
  · rw [hC, e.image_Iio] at hDerivative ⊢
    exact ⟨p.exists_matchingSignInLeftCell q (hCuts b hb) hLeft hDerivative,
      q.exists_matchingSignInLeftCell p (hCuts b hb).symm hLeft.symm
        (hDerivative.imp And.symm And.symm)⟩
  · rw [hC, Set.image_univ_of_surjective e.surjective] at hDerivative ⊢
    simp only [Set.mem_univ, true_implies, true_and] at hDerivative ⊢
    exact ⟨p.exists_matchingSignOnLine q hLeft hRight hDerivative,
      q.exists_matchingSignOnLine p hLeft.symm hRight.symm
        (hDerivative.imp And.symm And.symm)⟩

/-- Common strict derivative directions give common strict
monotonicity directions on two order-connected sets. -/
private lemma Polynomial.sameMonotonicityOn_of_derivativeSigns (p q : Polynomial ℝ)
    {C D : Set ℝ} (hC : Set.OrdConnected C) (hD : Set.OrdConnected D)
    (hDerivative : ((∀ z ∈ C, 0 < p.derivative.eval z) ∧ (∀ z ∈ D, 0 < q.derivative.eval z)) ∨
      ((∀ z ∈ C, p.derivative.eval z < 0) ∧ (∀ z ∈ D, q.derivative.eval z < 0))) :
    (StrictMonoOn p.eval C ∧ StrictMonoOn q.eval D) ∨
      (StrictAntiOn p.eval C ∧ StrictAntiOn q.eval D) := by
  -- Apply the mean-value criteria on the two convex cells.
  have mono (f : Polynomial ℝ) {S : Set ℝ} (hS : Set.OrdConnected S)
      (hf : ∀ z ∈ S, 0 < f.derivative.eval z) : StrictMonoOn f.eval S := by
    refine strictMonoOn_of_deriv_pos hS.convex f.differentiable.continuous.continuousOn ?_
    intro z hz
    simpa only [Polynomial.deriv] using hf z (interior_subset hz)
  have anti (f : Polynomial ℝ) {S : Set ℝ} (hS : Set.OrdConnected S)
      (hf : ∀ z ∈ S, f.derivative.eval z < 0) : StrictAntiOn f.eval S := by
    refine strictAntiOn_of_deriv_neg hS.convex f.differentiable.continuous.continuousOn ?_
    intro z hz
    simpa only [Polynomial.deriv] using hf z (interior_subset hz)
  exact hDerivative.imp (fun h ↦ ⟨mono p hC h.1, mono q hD h.2⟩)
    (fun h ↦ ⟨anti p hC h.1, anti q hD h.2⟩)

/-- A map preserving the order and roots of cells that realize the
same signs and have the same strict monotonicity direction preserves their polynomial signs. -/
private lemma Polynomial.sign_eval_eq_of_matchingCell (p q : Polynomial ℝ)
    {C D : Set ℝ} (hD : Set.OrdConnected D) {E : ℝ → ℝ} (hE : StrictMono E)
    (hMap : Set.MapsTo E C D) (hRoot : ∀ r ∈ C, p.eval r = 0 → q.eval (E r) = 0)
    (hMono : (StrictMonoOn p.eval C ∧ StrictMonoOn q.eval D) ∨
      (StrictAntiOn p.eval C ∧ StrictAntiOn q.eval D))
    (hSigns : (∀ t ∈ C, ∃ s ∈ D, sign (p.eval t) = sign (q.eval s)) ∧
      (∀ s ∈ D, ∃ t ∈ C, sign (q.eval s) = sign (p.eval t)))
    {t : ℝ} (ht : t ∈ C) : sign (p.eval t) = sign (q.eval (E t)) := by
  -- When the cell has a root, signs follow by comparing the points with the paired roots.
  by_cases h : ∃ r ∈ C, p.eval r = 0
  · obtain ⟨r, hr, hp⟩ := h
    have hq := hRoot r hr hp
    rcases lt_trichotomy t r with htr | rfl | hrt
    · rcases hMono with ⟨hpm, hqm⟩ | ⟨hpm, hqm⟩
      · have hpLt := (hpm ht hr htr).trans_eq hp
        have hqLt := (hqm (hMap ht) (hMap hr) (hE htr)).trans_eq hq
        rw [sign_neg hpLt, sign_neg hqLt]
      · have hpGt := hp.symm.trans_lt (hpm ht hr htr)
        have hqGt := hq.symm.trans_lt (hqm (hMap ht) (hMap hr) (hE htr))
        rw [sign_pos hpGt, sign_pos hqGt]
    · rw [hp, hq]
    · rcases hMono with ⟨hpm, hqm⟩ | ⟨hpm, hqm⟩
      · have hpGt := hp.symm.trans_lt (hpm hr ht hrt)
        have hqGt := hq.symm.trans_lt (hqm (hMap hr) (hMap ht) (hE hrt))
        rw [sign_pos hpGt, sign_pos hqGt]
      · have hpLt := (hpm hr ht hrt).trans_eq hp
        have hqLt := (hqm (hMap hr) (hMap ht) (hE hrt)).trans_eq hq
        rw [sign_neg hpLt, sign_neg hqLt]
  · -- Otherwise reverse transfer excludes a root in D, so q has constant sign there.
    have hqNoRoot : ∀ s ∈ D, q.eval s ≠ 0 := by
      intro s hs hqs
      obtain ⟨z, hz, heq⟩ := hSigns.2 s hs
      exact h ⟨z, hz, sign_eq_zero_iff.mp (heq.symm.trans (sign_eq_zero_iff.mpr hqs))⟩
    obtain ⟨s, hs, heq⟩ := hSigns.1 t ht
    exact heq.trans (q.sign_eval_eq_on_rootFree hD hqNoRoot hs (hMap ht))

/-- An order alignment of the signs of two univariate families
can be refined to align the signs of an additional polynomial in each family. -/
private lemma Polynomial.refineSignAlignment {α : Type*} [Finite α]
    (f g : α → Polynomial ℝ) (p q : Polynomial ℝ) (e : ℝ ≃o ℝ)
    (hAlign : ∀ i t, sign ((f i).eval t) = sign ((g i).eval (e t)))
    (hDerivative : ∃ i, f i = p.derivative ∧ g i = q.derivative)
    (hPos : 0 < p.natDegree) (hDegree : p.natDegree = q.natDegree)
    (hLead : sign p.leadingCoeff = sign q.leadingCoeff)
    (hCuts : ∀ i, 0 < (f i).natDegree → ∀ t, (f i).eval t = 0 →
      sign (p.eval t) = sign (q.eval (e t))) :
    ∃ e' : ℝ ≃o ℝ, (∀ i t, sign ((f i).eval t) = sign ((g i).eval (e' t))) ∧
      ∀ t, sign (p.eval t) = sign (q.eval (e' t)) := by
  classical
  cases nonempty_fintype α
  -- Move each new root within its gap by postcomposing with a supported order automorphism.
  let A := (Finset.univ.filter fun i ↦ 0 < (f i).natDegree).biUnion fun i ↦ (f i).roots.toFinset
  let gap (x : ℝ) := Set.ordConnectedComponent (↑A : Set ℝ)ᶜ x
  have hMemA (z : ℝ) : z ∈ A ↔ ∃ i, 0 < (f i).natDegree ∧ (f i).eval z = 0 := by
    have hRoot (i : α) (hi : 0 < (f i).natDegree) :
        z ∈ (f i).roots ↔ (f i).eval z = 0 :=
      (Polynomial.mem_roots (Polynomial.ne_zero_of_natDegree_gt hi)).trans
        Polynomial.IsRoot.def
    simp only [A, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Multiset.mem_toFinset]
    exact exists_congr fun i ↦ and_congr_right fun hi ↦ hRoot i hi
  have hBoundary : ∀ z ∈ A, sign (p.eval z) = sign (q.eval (e z)) := by
    intro z hz
    obtain ⟨i, hi, hz⟩ := (hMemA z).mp hz
    exact hCuts i hi z hz
  have hLeft : sign p.leadingCoeff * (-1) ^ p.natDegree =
      sign q.leadingCoeff * (-1) ^ q.natDegree := by rw [hLead, hDegree]
  -- The derivative column supplies a common strict direction in every gap.
  obtain ⟨i, hiP, hiQ⟩ := hDerivative
  have hAlignDeriv (z : ℝ) : sign (p.derivative.eval z) = sign (q.derivative.eval (e z)) := by
    simpa only [hiP, hiQ] using hAlign i z
  have hNoDerivRoot {z : ℝ} (hz : z ∉ A) : p.derivative.eval z ≠ 0 := by
    intro hZero
    by_cases hd : p.derivative.natDegree = 0
    · have hc := (p.derivative.eval_eq_coeff_zero_of_natDegree_eq_zero hd z).symm.trans hZero
      have hp' := Polynomial.eq_C_of_natDegree_eq_zero hd
      rw [hc, Polynomial.C_0] at hp'
      exact (Polynomial.derivative_ne_zero.mpr hPos.ne') hp'
    · exact hz ((hMemA z).mpr ⟨i, hiP.symm ▸ Nat.pos_of_ne_zero hd, hiP.symm ▸ hZero⟩)
  have hDirection {x : ℝ} (hx : x ∉ A) := p.sameDerivativeDirectionOnGap q e hx
    (fun _ hz ↦ hNoDerivRoot (Set.ordConnectedComponent_subset hz)) hAlignDeriv
  have hSigns {x : ℝ} (hx : x ∉ A) :=
    p.exists_matchingSignInGap q e hx hBoundary hLeft hLead (hDirection hx)
  have hMono {x : ℝ} (hx : x ∉ A) := p.sameMonotonicityOn_of_derivativeSigns q
    (inferInstance : Set.OrdConnected (gap x)) (Set.ordConnected_image e) (hDirection hx)
  -- Strictness makes the source roots outside A unique in their respective gaps.
  let T := p.roots.toFinset \ A
  have hp := Polynomial.ne_zero_of_natDegree_gt hPos
  have hMemT (z : ℝ) : z ∈ T ↔ p.eval z = 0 ∧ z ∉ A := by
    simp only [T, Finset.mem_sdiff, Multiset.mem_toFinset, Polynomial.mem_roots hp,
      Polynomial.IsRoot.def]
  have hChoice (r : ℝ) (hr : r ∈ T) : ∃ s ∈ e '' gap r, q.eval s = 0 := by
    obtain ⟨hrZero, hrA⟩ := (hMemT r).mp hr
    have hrGap : r ∈ gap r := Set.self_mem_ordConnectedComponent.mpr hrA
    obtain ⟨s, hs, heq⟩ := (hSigns hrA).1 r hrGap
    exact ⟨s, hs, sign_eq_zero_iff.mp (heq.symm.trans (sign_eq_zero_iff.mpr hrZero))⟩
  let v (r : ℝ) := if hr : r ∈ T then (hChoice r hr).choose else e r
  have hv {r : ℝ} (hr : r ∈ T) : v r ∈ e '' gap r ∧ q.eval (v r) = 0 := by
    simpa only [v, dite_eq_left hr] using (hChoice r hr).choose_spec
  have hUnique (r : ℝ) (hr : r ∈ T) (z : ℝ) (hz : z ∈ T) (hzGap : z ∈ gap r) : z = r := by
    obtain ⟨hrZero, hrA⟩ := (hMemT r).mp hr
    have hrGap : r ∈ gap r := Set.self_mem_ordConnectedComponent.mpr hrA
    have heq := ((hMemT z).mp hz).1.trans hrZero.symm
    rcases hMono hrA with ⟨hm, _⟩ | ⟨hm, _⟩
    · exact hm.injOn hzGap hrGap heq
    · exact hm.injOn hzGap hrGap heq
  obtain ⟨E, hEA, hET⟩ := A.exists_alignPointsInGaps T e v
    (fun z hz ↦ ((hMemT z).mp hz).2) (fun _ hz ↦ (hv hz).1) hUnique
  -- The new alignment preserves each gap image and every root matched within it.
  have hMap {x : ℝ} (hx : x ∉ A) : Set.MapsTo E (gap x) (e '' gap x) := by
    have hEq : E '' gap x = e '' gap x := Finset.imageOrdConnectedComponentCompl_eq_of_eqOn hx hEA
    intro z hz
    exact hEq ▸ Set.mem_image_of_mem E hz
  have hRoot {x : ℝ} {r : ℝ} (hr : r ∈ gap x) (hZero : p.eval r = 0) : q.eval (E r) = 0 := by
    have hrT := (hMemT r).mpr ⟨hZero, Set.ordConnectedComponent_subset hr⟩
    rw [hET hrT]
    exact (hv hrT).2
  refine ⟨E, ?_, ?_⟩
  · intro j t
    by_cases ht : t ∈ A
    · rw [hEA ht]
      exact hAlign j t
    · have htGap : t ∈ gap t := Set.self_mem_ordConnectedComponent.mpr ht
      obtain ⟨z, hz, heq⟩ := hMap ht htGap
      have hSame : sign ((f j).eval t) = sign ((f j).eval z) := by
        by_cases hj : (f j).natDegree = 0
        · rw [(f j).eval_eq_coeff_zero_of_natDegree_eq_zero hj t,
            (f j).eval_eq_coeff_zero_of_natDegree_eq_zero hj z]
        · refine (f j).sign_eval_eq_on_rootFree inferInstance ?_ htGap hz
          intro w hw hZero
          exact Set.ordConnectedComponent_subset hw
            ((hMemA w).mpr ⟨j, Nat.pos_of_ne_zero hj, hZero⟩)
      exact hSame.trans ((hAlign j z).trans (congrArg (fun y ↦ sign ((g j).eval y)) heq))
  · intro t
    by_cases ht : t ∈ A
    · rw [hEA ht]
      exact hBoundary t ht
    · exact p.sign_eval_eq_of_matchingCell q (Set.ordConnected_image e) E.strictMono
        (hMap ht) (fun _ ↦ hRoot) (hMono ht) (hSigns ht)
        (Set.self_mem_ordConnectedComponent.mpr ht)

/-- Coefficient-sign agreement fixes the specialized degree of a
parametric polynomial. -/
private lemma Polynomial.natDegree_map_eq_of_coeffSignEq {R : Type*} [Semiring R]
    (p : Polynomial R) (f g : R →+* ℝ) (h : ∀ n, sign (f (p.coeff n)) = sign (g (p.coeff n))) :
    (p.map f).natDegree = (p.map g).natDegree := by
  -- Each degree is bounded by the other because all higher coefficients vanish together.
  apply le_antisymm
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
    rw [Polynomial.coeff_map, ← sign_eq_zero_iff, h n, sign_eq_zero_iff, ← Polynomial.coeff_map]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hn
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
    rw [Polynomial.coeff_map, ← sign_eq_zero_iff, ← h n, sign_eq_zero_iff, ← Polynomial.coeff_map]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hn

/-- Truncating above a degree bound does not alter any
specialization satisfying that bound. -/
private lemma Polynomial.map_ofFn_coeff_eq {R : Type*} [Semiring R] [DecidableEq R]
    (p : Polynomial R) (f : R →+* ℝ) {d : ℕ} (hd : (p.map f).natDegree < d) :
    (Polynomial.ofFn d (fun j ↦ p.coeff j)).map f = p.map f := by
  -- Below the cutoff the coefficients are identical; above it both vanish.
  ext j
  rw [Polynomial.coeff_map]
  by_cases hj : j < d
  · rw [Polynomial.ofFn_coeff_eq_val_of_lt _ hj, Polynomial.coeff_map]
  · rw [Polynomial.ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt hj), map_zero,
      Polynomial.coeff_eq_zero_of_natDegree_lt (hd.trans_le (le_of_not_gt hj))]

/-- Replacing a column by strictly lower-degree columns decreases
the multiset of degrees, even when some columns are already present. -/
private lemma Polynomial.degreeMultiset_decreases {R : Type*} [Semiring R]
    [DecidableEq (Polynomial R)] (remaining added : Finset (Polynomial R))
    (p : Polynomial R) (hp : p ∉ remaining) (hSmall : ∀ q ∈ added, q.natDegree < p.natDegree) :
    Multiset.IsDershowitzMannaLT ((remaining ∪ added).val.map natDegree)
      ((insert p remaining).val.map natDegree) := by
  -- Subtract repeated columns before decomposing the union into disjoint multisets.
  refine ⟨remaining.val.map natDegree, (added \ remaining).val.map natDegree,
    {p.natDegree}, Multiset.singleton_ne_zero _, ?_, ?_, ?_⟩
  · rw [← Finset.union_sdiff_self_eq_union, ← Finset.disjUnion_eq_union _ _ Finset.disjoint_sdiff]
    exact Multiset.map_add _ _ _
  · rw [Finset.insert_val_of_notMem hp, Multiset.map_cons, ← Multiset.singleton_add, add_comm]
  · intro d hd
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hd
    exact ⟨_, Multiset.mem_singleton_self _, hSmall q (Finset.mem_sdiff.mp hq).1⟩

/-- Finitely many coefficient-parameter signs determine an order
alignment of the sign vectors of all real specializations of a finite family. -/
lemma Polynomial.specializationOrderedSignControl {ι : Type*}
    (family : Finset (Polynomial (MvPolynomial ι ℝ))) :
    ∃ controls : Finset (MvPolynomial ι ℝ), ∀ x y : ι → ℝ,
      (∀ p ∈ controls, sign (MvPolynomial.eval x p) = sign (MvPolynomial.eval y p)) →
      ∃ e : ℝ ≃o ℝ, ∀ t : ℝ, ∀ p ∈ family,
        sign ((p.map (MvPolynomial.eval x)).eval t) =
          sign ((p.map (MvPolynomial.eval y)).eval (e t)) := by
  classical
  -- Replacing one polynomial by smaller ones decreases the degree multiset.
  let measure (s : Finset (Polynomial (MvPolynomial ι ℝ))) := s.val.map natDegree
  let wf := InvImage.wf measure Multiset.wellFounded_isDershowitzMannaLT
  induction family using wf.induction with
  | h family ih =>
    let coefficients (s : Finset (Polynomial (MvPolynomial ι ℝ))) :=
      s.biUnion fun p ↦ p.support.image p.coeff
    have coeffSign (s) (x y : ι → ℝ)
        (h : ∀ test ∈ coefficients s, sign (MvPolynomial.eval x test) =
          sign (MvPolynomial.eval y test)) (p) (hp : p ∈ s) (n : ℕ) :
        sign (MvPolynomial.eval x (p.coeff n)) = sign (MvPolynomial.eval y (p.coeff n)) := by
      by_cases hn : n ∈ p.support
      · exact h _ (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image.mpr ⟨n, hn, rfl⟩⟩)
      · have hZero : p.coeff n = 0 := by simpa only [Polynomial.mem_support_iff, not_not] using hn
        simp only [hZero, map_zero]
    by_cases hPos : ∃ p ∈ family, 0 < p.natDegree
    swap
    · -- Constants have no cuts and are controlled by their constant coefficients.
      refine ⟨coefficients family, fun x y h ↦ ⟨OrderIso.refl ℝ, fun t p hp ↦ ?_⟩⟩
      have hz : p.natDegree = 0 := Nat.eq_zero_of_not_pos (fun h ↦ hPos ⟨p, hp, h⟩)
      rw [Polynomial.eq_C_of_natDegree_eq_zero hz]
      simpa only [Polynomial.map_C, Polynomial.eval_C] using coeffSign family x y h p hp 0
    obtain ⟨pos, hMem, hPos'⟩ := hPos
    obtain ⟨p, hp, hMax⟩ := family.exists_max_image natDegree ⟨pos, hMem⟩
    have hpPos := hPos'.trans_le (hMax _ hMem)
    let rest := family.erase p
    have hErase : p ∉ rest := Finset.notMem_erase _ _
    have hReinsert : insert p rest = family := Finset.insert_erase hp
    have hRest : ∀ q ∈ rest, q.natDegree ≤ p.natDegree :=
      fun q hq ↦ hMax q (Finset.mem_of_mem_erase hq)
    -- Keep the degree when it survives specialization; otherwise replace by a truncation.
    obtain ⟨added, hDeriv, hSmall, hRemainder⟩ := p.exists_signTableAuxiliaries hpPos rest hRest
    let augmented := rest ∪ added
    have hAug : Multiset.IsDershowitzMannaLT (measure augmented) (measure family) := by
      rw [← hReinsert]
      exact degreeMultiset_decreases rest added p hErase hSmall
    obtain ⟨augTests, hAugTests⟩ := ih augmented hAug
    let trunc (d : Fin p.natDegree) := Polynomial.ofFn (d.val + 1) (fun i ↦ p.coeff i)
    let reduced (d : Fin p.natDegree) := rest ∪ {trunc d}
    have hReduce (d : Fin p.natDegree) :
        Multiset.IsDershowitzMannaLT (measure (reduced d)) (measure family) := by
      rw [← hReinsert]
      refine degreeMultiset_decreases rest {trunc d} p hErase ?_
      intro q hq
      obtain rfl := Finset.mem_singleton.mp hq
      exact (Polynomial.ofFn_natDegree_lt (Nat.succ_pos _) _).trans_le (Nat.succ_le_of_lt d.isLt)
    choose redTests hRedTests using fun d ↦ ih (reduced d) (hReduce d)
    refine ⟨coefficients (insert p augmented) ∪ (augTests ∪ Finset.univ.biUnion redTests), ?_⟩
    intro x y h
    have hc : ∀ q ∈ insert p augmented, ∀ j,
        sign (MvPolynomial.eval x (q.coeff j)) = sign (MvPolynomial.eval y (q.coeff j)) :=
      coeffSign _ x y (fun a ha ↦ h _ (Finset.mem_union_left _ ha))
    let f := MvPolynomial.eval x
    let g := MvPolynomial.eval y
    have hDeg (q) (hq : q ∈ insert p augmented) : (q.map f).natDegree = (q.map g).natDegree :=
      q.natDegree_map_eq_of_coeffSignEq f g (hc q hq)
    have hpMem : p ∈ insert p augmented := Finset.mem_insert_self _ _
    have hEq := hDeg p hpMem
    by_cases hFull : (p.map f).natDegree = p.natDegree
    · -- Remainders align the removed polynomial's sign at every old cut.
      obtain ⟨e, he⟩ := hAugTests x y (fun a ha ↦ h _
        (Finset.mem_union_right _ (Finset.mem_union_left _ ha)))
      have hDC : ∃ i : augmented, i.val.map f = (p.map f).derivative ∧
          i.val.map g = (p.map g).derivative :=
        ⟨⟨p.derivative, Finset.mem_union_right _ hDeriv⟩,
          (Polynomial.derivative_map p f).symm, (Polynomial.derivative_map p g).symm⟩
      have hLC : sign (p.map f).leadingCoeff = sign (p.map g).leadingCoeff := by
        rw [← Polynomial.coeff_natDegree, ← Polynomial.coeff_natDegree, ← hEq,
          Polynomial.coeff_map, Polynomial.coeff_map]
        exact hc _ hpMem _
      have hBoundary (i : augmented) (hi : 0 < (i.val.map f).natDegree) (t : ℝ)
          (ht : (i.val.map f).eval t = 0) :
          sign ((p.map f).eval t) = sign ((p.map g).eval (e t)) := by
        have hCut : (i.val.map g).eval (e t) = 0 := by
          apply sign_eq_zero_iff.mp
          rw [← he t _ i.property, ht, sign_zero]
        obtain ⟨r, hr, _, hR⟩ := hRemainder i.val (Finset.mem_union.mp i.property) _ hi
          Polynomial.natDegree_map_le
        exact (hR f rfl t ht).symm.trans ((he t r (Finset.mem_union_right _ hr)).trans
          (hR g (hDeg _ (Finset.mem_insert_of_mem i.property)).symm _ hCut))
      obtain ⟨e', hOld, hNew⟩ := refineSignAlignment
        (fun i : augmented ↦ i.val.map f) (fun i : augmented ↦ i.val.map g)
        (p.map f) (p.map g) e (fun i t ↦ he t i.val i.property) hDC (hFull.symm ▸ hpPos) hEq hLC
        hBoundary
      refine ⟨e', fun t q hq ↦ ?_⟩
      rcases Finset.mem_insert.mp (hReinsert.symm ▸ hq) with rfl | hq
      · exact hNew t
      · exact hOld ⟨q, Finset.mem_union_left _ hq⟩ t
    · -- Truncating a vanishing leading part does not change either specialization.
      have hd := lt_of_le_of_ne Polynomial.natDegree_map_le hFull
      let d : Fin p.natDegree := ⟨(p.map f).natDegree, hd⟩
      obtain ⟨e', he'⟩ := hRedTests d x y (fun a ha ↦ h _ (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨d, Finset.mem_univ _, ha⟩))))
      refine ⟨e', fun t q hq ↦ ?_⟩
      rcases Finset.mem_insert.mp (hReinsert.symm ▸ hq) with hqp | hq
      · have hf : (trunc d).map f = p.map f := p.map_ofFn_coeff_eq f (Nat.lt_succ_self _)
        have hgDegree : (p.map g).natDegree < d.val + 1 := hEq ▸ Nat.lt_succ_self d.val
        have hg : (trunc d).map g = p.map g := p.map_ofFn_coeff_eq g hgDegree
        simpa only [hqp, hf, hg, f, g] using he' t (trunc d)
          (Finset.mem_union_right _ (Finset.mem_singleton_self _))
      · exact he' t q (Finset.mem_union_left _ hq)

/-- Parameter signs control which sign vectors can be realized
in a real specialization. -/
lemma Polynomial.specializationSignControl {ι : Type*}
    (family : Finset (Polynomial (MvPolynomial ι ℝ))) :
    ∃ controls : Finset (MvPolynomial ι ℝ), ∀ x y : ι → ℝ,
      (∀ p ∈ controls, sign (MvPolynomial.eval x p) = sign (MvPolynomial.eval y p)) →
      ∀ t : ℝ, ∃ s : ℝ, ∀ p ∈ family,
        sign ((p.map (MvPolynomial.eval x)).eval t) =
          sign ((p.map (MvPolynomial.eval y)).eval s) := by
  -- Transport the sample through the order alignment of the two fibers.
  obtain ⟨tests, hTests⟩ := specializationOrderedSignControl family
  refine ⟨tests, fun x y h t ↦ ?_⟩
  obtain ⟨e, he⟩ := hTests x y h
  exact ⟨e t, he t⟩

open scoped Polynomial

/-- A finite family of natural-number degrees can be
inducted on by removing a maximal member and adjoining finitely many members
of strictly smaller degree. -/
private lemma Finset.inductionOnMaxDegree {α : Type*} [DecidableEq α]
    (degree : α → ℕ) (P : Finset α → Prop)
    (hzero : ∀ Q, (∀ q ∈ Q, degree q = 0) → P Q)
    (hstep : ∀ N > 0, ∀ Q, (∀ q ∈ Q, degree q ≤ N) →
      ∀ p ∈ Q, degree p = N →
      (∀ R, (∀ r ∈ R, degree r < N) → P (Q.erase p ∪ R)) → P Q)
    (Q : Finset α) : P Q := by
  classical
  suffices h : ∀ N : ℕ, ∀ Q' : Finset α, (∀ q ∈ Q', degree q ≤ N) → P Q' from
    h (Q.sup degree) Q fun _ hq ↦ Finset.le_sup hq
  intro N
  induction N with
  | zero =>
    exact fun Q hQ ↦ hzero Q fun q hq ↦ Nat.eq_zero_of_le_zero (hQ q hq)
  | succ N ih =>
    -- At the fixed degree bound, count the columns whose degree attains it.
    suffices h : ∀ k : ℕ, ∀ Q' : Finset α, (∀ q ∈ Q', degree q ≤ N + 1) →
        (Q'.filter (fun q ↦ degree q = N + 1)).card = k → P Q' from
      fun Q' hQ' ↦ h _ Q' hQ' rfl
    intro k
    induction k using Nat.strong_induction_on with
    | h k ihCount =>
      intro Q' hQ' hk
      by_cases htop : (Q'.filter (fun q ↦ degree q = N + 1)).Nonempty
      · obtain ⟨p, hp⟩ := htop
        obtain ⟨hpQ, hpN⟩ := Finset.mem_filter.mp hp
        refine hstep (N + 1) (Nat.succ_pos _) Q' hQ' p hpQ hpN fun R hR ↦ ?_
        have hfilter : ((Q'.erase p ∪ R).filter (fun q ↦ degree q = N + 1)) =
            (Q'.filter (fun q ↦ degree q = N + 1)).erase p := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_erase]
          exact ⟨fun ⟨hm, hd⟩ ↦ hm.elim (fun h ↦ ⟨h.1, h.2, hd⟩)
              (fun h ↦ ((hR q h).ne hd).elim),
            fun ⟨hn, hm, hd⟩ ↦ ⟨Or.inl ⟨hn, hm⟩, hd⟩⟩
        refine ihCount _ ?_ _ (fun q hq ↦ ?_) rfl
        · rw [hfilter, ← hk]
          exact Finset.card_erase_lt_of_mem hp
        · rcases Finset.mem_union.mp hq with he | hr
          · exact hQ' q (Finset.mem_of_mem_erase he)
          · exact (hR q hr).le
      · -- If no column attains the bound, drop to the previous degree.
        refine ih Q' fun q hq ↦ Nat.lt_succ_iff.mp (lt_of_le_of_ne (hQ' q hq) ?_)
        exact fun he ↦ htop ⟨q, Finset.mem_filter.mpr ⟨hq, he⟩⟩

namespace Polynomial

/-- The cuts of a polynomial family are the real
zeros of its nonconstant members. -/
private def rootCuts {ι : Type*} (P : ι → ℝ[X]) : Set ℝ :=
  {x | ∃ i, 0 < (P i).natDegree ∧ (P i).IsRoot x}

/-- A finite polynomial family has finitely many cuts. -/
private lemma finiteRootCuts {ι : Type*} [Finite ι] (P : ι → ℝ[X]) : (rootCuts P).Finite := by
  -- Each nonconstant member contributes a finite root set.
  rw [rootCuts]
  have heq : {x | ∃ i, 0 < (P i).natDegree ∧ (P i).IsRoot x} =
      ⋃ i, {x | 0 < (P i).natDegree ∧ (P i).IsRoot x} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  rw [heq]
  refine Set.finite_iUnion fun i ↦ ?_
  by_cases hi : 0 < (P i).natDegree
  · exact (finite_setOfPred_isRoot (ne_zero_of_natDegree_gt hi)).subset fun _ hx ↦ hx.2
  · simp only [hi, false_and, Set.ofPred_false, Set.finite_empty]

/-- Two sign tables align if their cuts are order
isomorphic and each polynomial has matching signs throughout corresponding cells. -/
private def signsAligned {ι : Type*} (P Q : ι → ℝ[X]) : Prop :=
  ∃ e : rootCuts P ≃o rootCuts Q, ∀ x y,
    sameCutProfile Subtype.val (fun c ↦ (e c : ℝ)) x y →
    ∀ i, sign ((P i).eval x) = sign ((Q i).eval y)

/-- Every paired cut in an order alignment has
matching cut profiles, with equality allowed at the cut itself. -/
private lemma sameCutProfile_atCut {A B : Set ℝ} (e : A ≃o B) (a : A) :
    sameCutProfile Subtype.val (fun c ↦ (e c : ℝ)) a (e a) := by
  -- Both comparisons are preserved and reflected by the order isomorphism.
  rw [sameCutProfile]
  exact fun _ ↦ ⟨e.lt_iff_lt.symm, e.lt_iff_lt.symm⟩

/-- An order alignment carrying matching signs
restricts to the cuts of any subfamily whose roots it contains on both sides. -/
private lemma existsAlignedSignsOfContainingCuts {ι : Type*} {P Q : ι → ℝ[X]}
    {A B : Set ℝ} [Fintype A] (e : A ≃o B)
    (hA : rootCuts P ⊆ A) (hB : rootCuts Q ⊆ B)
    (hdeg : ∀ i, (P i).natDegree = (Q i).natDegree)
    (hsign : ∀ x y, sameCutProfile Subtype.val (fun c ↦ (e c : ℝ)) x y →
      ∀ i, sign ((P i).eval x) = sign ((Q i).eval y)) :
    ∃ e' : rootCuts P ≃o rootCuts Q,
      (∀ c : rootCuts P, (e' c : ℝ) = (e ⟨c, hA c.property⟩ : ℝ)) ∧
      ∀ x y, sameCutProfile Subtype.val (fun c ↦ (e' c : ℝ)) x y →
        ∀ i, sign ((P i).eval x) = sign ((Q i).eval y) := by
  -- At a paired cut, sign zero identifies exactly the retained roots.
  have hmem (c : A) : (c : ℝ) ∈ rootCuts P ↔ (e c : ℝ) ∈ rootCuts Q := by
    refine exists_congr fun i ↦ ?_
    rw [← hdeg i, IsRoot.def, IsRoot.def, ← sign_eq_zero_iff (a := (P i).eval (c : ℝ)),
      ← sign_eq_zero_iff (a := (Q i).eval (e c : ℝ)), hsign _ _ (sameCutProfile_atCut e c) i]
  let keep (c : rootCuts P) : A := ⟨c, hA c.property⟩
  let f (c : rootCuts P) : rootCuts Q := ⟨e (keep c), (hmem (keep c)).mp c.property⟩
  have hmono : StrictMono f := fun _ _ h ↦ e.strictMono h
  have hsurj : Function.Surjective f := by
    intro b
    let b' : B := ⟨b, hB b.property⟩
    obtain ⟨c, hc⟩ := e.surjective b'
    have hright : (e c : ℝ) ∈ rootCuts Q := hc.symm ▸ b.property
    have hval : (e c : ℝ) = (b : ℝ) := congrArg Subtype.val hc
    exact ⟨⟨c, (hmem c).mpr hright⟩, Subtype.ext hval⟩
  let e' := OrderIso.ofSurjective (OrderEmbedding.ofStrictMono f hmono) hsurj
  refine ⟨e', fun _ ↦ rfl, fun x y hxy i ↦ ?_⟩
  -- The discarded cuts are not needed once all roots of the column are retained.
  refine eval_sign_eq_of_restrictCuts keep (fun _ _ ↦ e.lt_iff_lt.symm) ?_
    (fun x y hxy ↦ hsign x y hxy i) hxy
  by_cases hz : (Q i).natDegree = 0
  · exact Or.inl hz
  · right
    intro z hzroot
    let z' : rootCuts Q := ⟨z, i, Nat.pos_of_ne_zero hz, hzroot⟩
    obtain ⟨w, hw⟩ := hsurj z'
    exact ⟨w, (congrArg Subtype.val hw).symm⟩

/-- Evaluating a derivative at a root is possible
only when the derivative of the nonconstant polynomial has positive degree. -/
private lemma derivativeDegreePosOfRoot {p : ℝ[X]} (hp : 0 < p.natDegree)
    {x : ℝ} (hx : p.derivative.IsRoot x) : 0 < p.derivative.natDegree := by
  -- A nonzero constant has no roots, and the derivative is nonzero.
  by_contra! h
  obtain ⟨c, hc⟩ := natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero h)
  have hx' : p.derivative.eval x = 0 := hx
  rw [← hc, eval_C] at hx'
  exact (derivative_ne_zero.mpr hp.ne') (hc.symm.trans (hx' ▸ C_0))

/-- Positive scaling at divisor roots preserves
the remainder's evaluation sign there. -/
private lemma existsSignRemainder {R : Type*} [CommRing R] (p q : R[X]) (k d : ℕ) :
    ∃ r : R[X], ∀ φ : R →+* ℝ, (p.map φ).natDegree ≤ k → (q.map φ).natDegree = d →
      (r.map φ).natDegree ≤ d - 1 ∧ (0 < d → ∀ z, (q.map φ).IsRoot z →
        sign ((p.map φ).eval z) = sign ((r.map φ).eval z)) := by
  -- Degree-zero divisors contribute no cuts and need no remainder constraint.
  by_cases hd : 0 < d
  · obtain ⟨r, hr⟩ := existsPositiveScaledRemainder p q k d hd
    refine ⟨r, fun φ hp hq ↦ ⟨Nat.le_sub_one_of_lt (hr φ hp hq).1, fun _ z hz ↦ ?_⟩⟩
    obtain ⟨c, hc, he⟩ := (hr φ hp hq).2 z hz
    rw [he, sign_mul, sign_pos hc, one_mul]
  · refine ⟨0, fun φ _ _ ↦ ⟨?_, fun hd' ↦ (hd hd').elim⟩⟩
    simp only [Polynomial.map_zero, natDegree_zero, Nat.zero_le]

/-- A table of constants is aligned whenever
corresponding constant coefficients have the same signs. -/
private lemma signsAlignedOfConstants {ι : Type*} {P Q : ι → ℝ[X]}
    (hP : ∀ i, (P i).natDegree = 0) (hQ : ∀ i, (Q i).natDegree = 0)
    (hsg : ∀ i, sign (P i).leadingCoeff = sign (Q i).leadingCoeff) : signsAligned P Q := by
  -- Neither family has any cuts; the signs are constant on the whole line.
  have he : ∀ {F : ι → ℝ[X]}, (∀ i, (F i).natDegree = 0) → rootCuts F = ∅ := by
    intro F hF
    refine Set.eq_empty_iff_forall_notMem.mpr fun z ⟨i, hi, _⟩ ↦ ?_
    exact hi.ne' (hF i)
  refine ⟨Set.orderIsoOfEq _ _ ((he hP).trans (he hQ).symm), fun x y _ i ↦ ?_⟩
  rw [eval_sign_eq_leadingCoeff_sign_of_natDegree_zero (hP i),
    eval_sign_eq_leadingCoeff_sign_of_natDegree_zero (hQ i), hsg i]

/-- A cut alignment of the other columns and
the derivative extends to the full family by inserting the remaining roots. -/
private lemma signsAlignedOfAdjoined {ι : Type*} {P Q : ι → ℝ[X]} (index : ι)
    {A B : Set ℝ} (hA : A.Finite) (e : A ≃o B)
    (hdeg : ∀ i, (P i).natDegree = (Q i).natDegree)
    (hpos : 0 < (P index).natDegree)
    (hlead : sign (P index).leadingCoeff = sign (Q index).leadingCoeff)
    (hLeft : ∀ i ≠ index, 0 < (P i).natDegree → {x | (P i).IsRoot x} ⊆ A)
    (hRight : ∀ i ≠ index, 0 < (Q i).natDegree → {x | (Q i).IsRoot x} ⊆ B)
    (hDerivLeft : {x | (P index).derivative.IsRoot x} ⊆ A)
    (hDerivRight : {x | (Q index).derivative.IsRoot x} ⊆ B)
    (hcut : ∀ c : A, sign ((P index).eval (c : ℝ)) = sign ((Q index).eval (e c : ℝ)))
    (hcell : ∀ x y, sameCutProfile Subtype.val (fun c ↦ (e c : ℝ)) x y →
      (∀ i ≠ index, sign ((P i).eval x) = sign ((Q i).eval y)) ∧
      sign ((P index).derivative.eval x) = sign ((Q index).derivative.eval y)) :
    signsAligned P Q := by
  -- Local instance justification (finite data): The old cuts are given as a finite set.
  let _ : Fintype A := hA.fintype
  have horder (a b : A) : (a : ℝ) < b ↔ (e a : ℝ) < e b := e.lt_iff_lt.symm
  have hcoverL (x : ℝ) (hx : (P index).derivative.eval x = 0) : ∃ c : A, x = (c : ℝ) :=
    ⟨⟨x, hDerivLeft hx⟩, rfl⟩
  have hcoverR (x : ℝ) (hx : (Q index).derivative.eval x = 0) : ∃ c : A, x = (e c : ℝ) :=
    let cut : B := ⟨x, hDerivRight hx⟩
    ⟨e.symm cut, (congrArg Subtype.val (e.apply_symm_apply cut)).symm⟩
  obtain ⟨hbot, htop⟩ := exists_pairedTailSigns hpos (hdeg index) hlead
  -- Insert roots using the paired cut signs and the derivative signs in the gaps.
  obtain ⟨iso, hIso⟩ := exists_orderIso_insertRoots horder hcut hcoverL hcoverR hbot htop
    (fun x y h ↦ (hcell x y h).2)
  have hRange : Set.range (fun c : A ↦ (e c : ℝ)) = B := by
    ext x
    exact ⟨fun ⟨c, hc⟩ ↦ hc ▸ (e c).property,
      fun hx ↦ ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩⟩
  have hLeft' : rootCuts P ⊆ Set.range (Subtype.val : A → ℝ) ∪ {x | (P index).IsRoot x} := by
    classical
    rintro x ⟨i, hi, hx⟩
    by_cases he : i = index
    · exact Or.inr (he ▸ hx)
    · exact Or.inl ⟨⟨x, hLeft i he hi hx⟩, rfl⟩
  have hRight' : rootCuts Q ⊆ Set.range (fun c : A ↦ (e c : ℝ)) ∪ {x | (Q index).IsRoot x} := by
    classical
    rw [hRange]
    rintro x ⟨i, hi, hx⟩
    by_cases he : i = index
    · exact Or.inr (he ▸ hx)
    · exact Or.inl (hRight i he hi hx)
  have hFinite := (Set.finite_range (Subtype.val : A → ℝ)).union
    (finite_setOfPred_isRoot (ne_zero_of_natDegree_gt hpos))
  -- Local instance justification (finite data): The inserted root set is finite by hFinite.
  let _ := hFinite.fintype
  have hsign' (x y : ℝ) (h : sameCutProfile Subtype.val (fun c ↦ (iso c : ℝ)) x y)
      (i : ι) : sign ((P i).eval x) = sign ((Q i).eval y) := by
    classical
    obtain ⟨hxy, hsign⟩ := (hIso x y).mp h
    by_cases he : i = index
    · exact he.symm ▸ hsign
    · exact (hcell x y hxy).1 i he
  obtain ⟨aligned, _, hsign⟩ := existsAlignedSignsOfContainingCuts iso hLeft' hRight' hdeg hsign'
  exact ⟨aligned, hsign⟩

/-- Real specialization admits a finite
coefficient-sign certificate for bounded-degree ordered root tables. -/
private lemma existsBoundedSpecializationSignCertificate {R : Type*} [CommRing R]
    (S : Finset (R[X] × ℕ)) : ∃ tests : Finset R, ∀ φ ψ : R →+* ℝ,
      (∀ a : S, (a.val.1.map φ).natDegree ≤ a.val.2) →
      (∀ a : S, (a.val.1.map ψ).natDegree ≤ a.val.2) →
      (∀ c ∈ tests, sign (φ c) = sign (ψ c)) →
      signsAligned (fun a : S ↦ a.val.1.map φ) (fun a : S ↦ a.val.1.map ψ) := by
  classical
  -- The maximal degree bound and its multiplicity decrease after every division step.
  refine Finset.inductionOnMaxDegree Prod.snd (fun S ↦ ∃ tests : Finset R,
    ∀ φ ψ : R →+* ℝ, (∀ a : S, (a.val.1.map φ).natDegree ≤ a.val.2) →
      (∀ a : S, (a.val.1.map ψ).natDegree ≤ a.val.2) →
      (∀ c ∈ tests, sign (φ c) = sign (ψ c)) →
      signsAligned (fun a : S ↦ a.val.1.map φ) (fun a : S ↦ a.val.1.map ψ)) ?_ ?_ S
  · intro S hS
    obtain ⟨tests, htests⟩ := exists_degreeAndLeadingSign_certificate (fun a : S ↦ a.val.1)
    exact ⟨tests, fun φ ψ hφ hψ he ↦ signsAlignedOfConstants
      (fun a ↦ Nat.eq_zero_of_le_zero ((hφ a).trans_eq (hS _ a.property)))
      (fun a ↦ Nat.eq_zero_of_le_zero ((hψ a).trans_eq (hS _ a.property)))
      (fun a ↦ (htests φ ψ he a).2)⟩
  · intro k hk S hSk p hp hpk ih
    obtain ⟨base, hbase⟩ := exists_degreeAndLeadingSign_certificate (fun a : S ↦ a.val.1)
    let Valid := {φ : R →+* ℝ // ∀ a : S, (a.val.1.map φ).natDegree ≤ a.val.2}
    let observe (φ : Valid) (c : R) := sign (φ.val c)
    let Rsign (φ ψ : Valid) :=
      signsAligned (fun a : S ↦ a.val.1.map φ.val) (fun a : S ↦ a.val.1.map ψ.val)
    suffices h : ∃ tests : Finset R, ∀ {φ ψ : Valid},
        (∀ c ∈ tests, observe φ c = observe ψ c) → Rsign φ ψ by
      obtain ⟨tests, ht⟩ := h
      exact ⟨tests, fun φ ψ hφ hψ he ↦ ht (φ := ⟨φ, hφ⟩) (ψ := ⟨ψ, hψ⟩) he⟩
    refine exists_signCertificate_of_strata observe base Rsign fun pattern ↦ ?_
    -- On an inhabited sign stratum all degrees are fixed by a representative.
    by_cases hinh : ∃ f : Valid, ∀ c : base, observe f c = pattern c
    · obtain ⟨f, hf⟩ := hinh
      let degree (a : R[X] × ℕ) := (a.1.map f.val).natDegree
      have hdeg (φ : Valid) (hφ : ∀ c : base, observe φ c = pattern c) (a : S) :
          (a.val.1.map φ.val).natDegree = degree a :=
        (hbase φ.val f.val (fun c hc ↦ (hφ ⟨c, hc⟩).trans (hf ⟨c, hc⟩).symm) a).1
      -- The smaller table contains the old columns, the derivative, and one remainder
      -- for each positive-degree divisor in the old columns or the derivative.
      let index : S := ⟨p, hp⟩
      let D : R[X] × ℕ := (p.1.derivative, degree p - 1)
      let B := insert D (S.erase p)
      have hD (φ : Valid) (hφ : ∀ c : base, observe φ c = pattern c) :
          (D.1.map φ.val).natDegree = D.2 := by
        simp only [D, ← derivative_map, natDegree_derivative, hdeg φ hφ index, index]
      have hdegree (φ : Valid) (hφ : ∀ c : base, observe φ c = pattern c) (b : B) :
          (b.val.1.map φ.val).natDegree = degree b := by
        rcases Finset.mem_insert.mp b.property with hb | hb
        · rw [hb, hD φ hφ, ← hD f hf]
        · exact hdeg φ hφ ⟨b, Finset.mem_of_mem_erase hb⟩
      have hDlt : D.2 < k := by
        have h := (f.property index).trans_eq hpk
        exact lt_of_le_of_lt (Nat.sub_le_sub_right h 1) (Nat.sub_lt hk Nat.one_pos)
      have hB (b : B) : degree b ≤ k := by
        rcases Finset.mem_insert.mp b.property with hb | hb
        · rw [hb]
          exact (hD f hf).le.trans hDlt.le
        · exact (f.property ⟨b, Finset.mem_of_mem_erase hb⟩).trans (hSk _ (Finset.mem_of_mem_erase hb))
      choose remainder hrem using fun b : B ↦ existsSignRemainder p.1 b.val.1 k (degree b)
      let tag (b : B) := (remainder b, degree b - 1)
      let more := insert D (Finset.univ.image tag)
      have hmore : ∀ q ∈ more, q.2 < k := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hDlt
        obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hq
        rw [← hb]
        exact lt_of_le_of_lt (Nat.sub_le_sub_right (hB b) 1) (Nat.sub_lt hk Nat.one_pos)
      let T := S.erase p ∪ more
      have hbound (φ : Valid) (hφ : ∀ c : base, observe φ c = pattern c) (q : T) :
          (q.val.1.map φ.val).natDegree ≤ q.val.2 := by
        rcases Finset.mem_union.mp q.property with hq | hq
        · exact φ.property ⟨q, Finset.mem_of_mem_erase hq⟩
        rcases Finset.mem_insert.mp hq with he | he
        · rw [he, hD φ hφ]
        obtain ⟨b, _, hb⟩ := Finset.mem_image.mp he
        rw [← hb]
        exact (hrem b φ.val ((φ.property index).trans_eq hpk) (hdegree φ hφ b)).1
      obtain ⟨tests, htests⟩ := ih more hmore
      refine ⟨tests, fun {φ ψ} hφ hψ htestsEq ↦ ?_⟩
      obtain ⟨ambient, hsign⟩ := htests φ.val ψ.val (hbound φ hφ) (hbound ψ hψ) htestsEq
      let U (b : B) := b.val.1.map φ.val
      let V (b : B) := b.val.1.map ψ.val
      let j (b : B) : T := ⟨b, Finset.mem_union.mpr ((Finset.mem_insert.mp b.property).elim
        (fun h ↦ Or.inr (Finset.mem_insert.mpr (Or.inl h))) Or.inl)⟩
      have hsub (χ : R →+* ℝ) : rootCuts (fun b : B ↦ b.val.1.map χ) ⊆
          rootCuts (fun q : T ↦ q.val.1.map χ) :=
        fun _ ⟨b, hb, hr⟩ ↦ ⟨j b, hb, hr⟩
      have hdegUV (b : B) : (U b).natDegree = (V b).natDegree :=
        (hdegree φ hφ b).trans (hdegree ψ hψ b).symm
      -- Restrict to the divisor roots before recovering the removed column's signs.
      -- Local instance justification (finite data): The recursive cut subtype is finite.
      let _ : Fintype (rootCuts (fun q : T ↦ q.val.1.map φ.val)) := (finiteRootCuts _).fintype
      obtain ⟨e, he, hcells⟩ := existsAlignedSignsOfContainingCuts ambient
        (hsub φ.val) (hsub ψ.val) hdegUV (fun x y h b ↦ hsign x y h (j b))
      let left (a : S) := a.val.1.map φ.val
      let right (a : S) := a.val.1.map ψ.val
      let old (a : S) (ha : a ≠ index) : B := ⟨a, Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨fun h ↦ ha (Subtype.ext h), a.property⟩)⟩
      have hagree (a : S) : (left a).natDegree = (right a).natDegree :=
        (hdeg φ hφ a).trans (hdeg ψ hψ a).symm
      have hlead (a : S) : sign (left a).leadingCoeff = sign (right a).leadingCoeff :=
        (hbase φ.val ψ.val (fun c hc ↦ (hφ ⟨c, hc⟩).trans (hψ ⟨c, hc⟩).symm) a).2
      by_cases hpositive : 0 < degree p
      · have hl : 0 < (left index).natDegree := (hdeg φ hφ index).symm ▸ hpositive
        have hr : 0 < (right index).natDegree := hagree index ▸ hl
        let derivIndex : B := ⟨D, Finset.mem_insert_self _ _⟩
        have hDL : U derivIndex = (left index).derivative := (derivative_map _ _).symm
        have hDR : V derivIndex = (right index).derivative := (derivative_map _ _).symm
        refine signsAlignedOfAdjoined (P := left) (Q := right)
          index (finiteRootCuts U) e hagree hl (hlead index)
          (fun a ha hpos x hx ↦ ⟨old a ha, hpos, hx⟩)
          (fun a ha hpos x hx ↦ ⟨old a ha, hpos, hx⟩) ?_ ?_ ?_ ?_
        · intro x hx
          have hp' : 0 < (U derivIndex).natDegree := hDL.symm ▸ derivativeDegreePosOfRoot hl hx
          have hz : (U derivIndex).IsRoot x := hDL.symm ▸ hx
          exact ⟨derivIndex, hp', hz⟩
        · intro x hx
          have hp' : 0 < (V derivIndex).natDegree := hDR.symm ▸ derivativeDegreePosOfRoot hr hx
          have hz : (V derivIndex).IsRoot x := hDR.symm ▸ hx
          exact ⟨derivIndex, hp', hz⟩
        · intro c
          obtain ⟨b, hb, hroot⟩ := c.property
          let r : T := ⟨tag b, Finset.mem_union_right _ (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem tag (Finset.mem_univ b)))⟩
          have hφb := hdegree φ hφ b
          have hψb := hdegree ψ hψ b
          have hdb : 0 < degree b := hφb ▸ hb
          let c' : rootCuts (fun q : T ↦ q.val.1.map φ.val) := ⟨c, hsub φ.val c.property⟩
          have hs : sign ((remainder b).map φ.val |>.eval (c : ℝ)) =
              sign ((remainder b).map ψ.val |>.eval (ambient c' : ℝ)) :=
            hsign _ _ (sameCutProfile_atCut ambient c') r
          have hsRoot := hcells _ _ (sameCutProfile_atCut e c) b
          have hroot' : (V b).IsRoot (e c) := sign_eq_zero_iff.mp
            (hsRoot.symm.trans (sign_eq_zero_iff.mpr hroot))
          have hremL := (hrem b φ.val ((φ.property index).trans_eq hpk) hφb).2 hdb _ hroot
          have hremR := (hrem b ψ.val ((ψ.property index).trans_eq hpk) hψb).2 hdb _ hroot'
          rw [he c] at hremR ⊢
          exact hremL.trans (hs.trans hremR.symm)
        · intro x y hxy
          have hd : sign ((U derivIndex).eval x) = sign ((V derivIndex).eval y) :=
            hcells x y hxy derivIndex
          rw [hDL, hDR] at hd
          exact ⟨fun a ha ↦ hcells x y hxy (old a ha), hd⟩
      · -- A constant column adds no roots, and its sign is already in the certificate.
        have hl : (left index).natDegree = 0 := (hdeg φ hφ index).trans (Nat.eq_zero_of_not_pos hpositive)
        have hr : (right index).natDegree = 0 := (hagree index).symm.trans hl
        have hLeft : rootCuts left ⊆ rootCuts U := by
          rintro x ⟨a, ha, hx⟩
          by_cases h : a = index
          · exact (ha.ne' (h.symm ▸ hl)).elim
          · exact ⟨old a h, ha, hx⟩
        have hRight : rootCuts right ⊆ rootCuts V := by
          rintro x ⟨a, ha, hx⟩
          by_cases h : a = index
          · exact (ha.ne' (h.symm ▸ hr)).elim
          · exact ⟨old a h, ha, hx⟩
        -- Local instance justification (finite data): Only the divisor roots are retained.
        let _ : Fintype (rootCuts U) := (finiteRootCuts U).fintype
        have hsign' (x y : ℝ) (h : sameCutProfile Subtype.val (fun c ↦ (e c : ℝ)) x y)
            (a : S) : sign ((left a).eval x) = sign ((right a).eval y) := by
          by_cases he : a = index
          · rw [he, eval_sign_eq_leadingCoeff_sign_of_natDegree_zero hl,
              eval_sign_eq_leadingCoeff_sign_of_natDegree_zero hr, hlead index]
          · exact hcells x y h (old a he)
        obtain ⟨aligned, _, ha⟩ := existsAlignedSignsOfContainingCuts e hLeft hRight hagree hsign'
        exact ⟨aligned, ha⟩
    · exact ⟨∅, fun hφ _ _ ↦ (hinh ⟨_, hφ⟩).elim⟩

/-- Finitely many coefficient signs determine the
univariate sign vectors attainable by real specializations of a finite family. -/
lemma existsSpecializationSignCertificate {R : Type*} [CommRing R]
    (Q : Finset R[X]) : ∃ tests : Finset R, ∀ φ ψ : R →+* ℝ,
      (∀ c ∈ tests, sign (φ c) = sign (ψ c)) →
      ∀ t : ℝ, ∃ u : ℝ, ∀ p ∈ Q, sign ((p.map φ).eval t) = sign ((p.map ψ).eval u) := by
  classical
  -- Formal degrees are valid upper bounds for every specialization.
  let tags (p : R[X]) := (p, p.natDegree)
  let S := Q.image tags
  have hbound (φ : R →+* ℝ) (a : S) : (a.val.1.map φ).natDegree ≤ a.val.2 := by
    obtain ⟨q, _, he⟩ := Finset.mem_image.mp a.property
    rw [← he]
    exact natDegree_map_le
  obtain ⟨tests, ht⟩ := existsBoundedSpecializationSignCertificate S
  refine ⟨tests, fun φ ψ he t ↦ ?_⟩
  obtain ⟨e, hsign⟩ := ht φ ψ (hbound φ) (hbound ψ) he
  -- Local instance justification (finite data): The root set is finite by its polynomial
  -- description, rather than by any typeclass on its ambient real line.
  let _ : Fintype (rootCuts (fun a : S ↦ a.val.1.map φ)) := (finiteRootCuts _).fintype
  have horder (a b : rootCuts (fun a : S ↦ a.val.1.map φ)) :
      (a : ℝ) < b ↔ (e a : ℝ) < e b := e.lt_iff_lt.symm
  obtain ⟨u, htu⟩ := exists_sameCutProfile_right horder t
  exact ⟨u, fun p hp ↦ hsign t u htu ⟨tags p, Finset.mem_image_of_mem tags hp⟩⟩

end Polynomial

namespace Polynomial

open Filter

/-- A polynomial has a remainder of degree below a positive
divisor bound that preserves its sign at every real specialized root of the divisor. -/
private lemma existsSignPreservingRemainder {A : Type*} [CommRing A]
    (P Q : A[X]) (e : ℕ) (he : 0 < e) (hQ : Q.natDegree ≤ e) :
    ∃ T : A[X], T.natDegree < e ∧
      ∀ (f : A →+* ℝ) (t : ℝ), f (Q.coeff e) ≠ 0 → (Q.map f).eval t = 0 →
        sign ((T.map f).eval t) = sign ((P.map f).eval t) := by
  obtain ⟨T, hT, h⟩ := exists_boundedSignPreservingRemainder P Q e he
  refine ⟨T, hT, fun f t hc ht ↦ h f (le_antisymm (natDegree_map_le.trans hQ) ?_) t ht⟩
  apply le_natDegree_of_ne_zero
  simpa only [coeff_map] using hc

/-- Truncation to a degree bound commutes with every specialization
whose degree is at most that bound. -/
private lemma existsTruncationOfDegreeBound {A : Type*} [CommRing A] (P : A[X]) (e : ℕ) :
    ∃ Q : A[X], Q.natDegree ≤ e ∧ Q.coeff e = P.coeff e ∧
      ∀ f : A →+* ℝ, (P.map f).natDegree ≤ e → Q.map f = P.map f := by
  classical
  let v : Fin (e + 1) → A := fun i ↦ P.coeff i
  exact ⟨ofFn (e + 1) v, Nat.le_of_lt_succ (ofFn_natDegree_lt (Nat.succ_pos e) v),
    ofFn_coeff_eq_val_of_lt v (Nat.lt_succ_self e),
    fun f hf ↦ P.map_ofFn_coeff_eq f (Nat.lt_succ_of_le hf)⟩

/-- On a positive degree branch, both the derivative and
the remainder modulo the derivative have symbolic representatives of lower degree. -/
private lemma existsDerivativeAndRemainderOnDegreeBranch {A : Type*} [CommRing A]
    (P : A[X]) {e : ℕ} (he : 0 < e) :
    ∃ D T : A[X], D.natDegree < e ∧ T.natDegree < e ∧
      ∀ f : A →+* ℝ, (P.map f).natDegree = e →
        D.map f = (P.map f).derivative ∧
          ∀ t : ℝ, (D.map f).eval t = 0 →
            sign ((T.map f).eval t) = sign ((P.map f).eval t) := by
  obtain ⟨P', hP', _, hTrunc⟩ := existsTruncationOfDegreeBound P e
  let D := P'.derivative
  have hD : D.natDegree < e :=
    ((natDegree_derivative_le P').trans (Nat.sub_le_sub_right hP' 1)).trans_lt
      (Nat.sub_lt he Nat.one_pos)
  have hSpecialize (f : A →+* ℝ) (hf : (P.map f).natDegree = e) :
      D.map f = (P.map f).derivative := by
    -- Compare differentiated coefficients before using the branch truncation identity.
    rw [← hTrunc f hf.le]
    ext n
    simp only [D, coeff_map, coeff_derivative, map_mul, map_add, map_natCast, map_one]
  by_cases hLinear : e = 1
  · refine ⟨D, 0, hD, ?_, fun f hf ↦ ⟨hSpecialize f hf, fun t ht ↦ ?_⟩⟩
    · simpa only [natDegree_zero] using he
    · -- A linear polynomial has a nonzero constant derivative and no critical point.
      have hCoeff : (P.map f).coeff 1 ≠ 0 := by
        rw [← hLinear, ← hf, coeff_natDegree]
        exact leadingCoeff_ne_zero.mpr fun hfZero ↦
          he.ne ((congrArg natDegree hfZero).symm.trans hf)
      have hZeroDeg : (P.map f).derivative.natDegree = 0 := by
        rw [natDegree_derivative, hf, hLinear]
      have hValue := congrArg (eval t) (eq_C_of_natDegree_eq_zero hZeroDeg)
      rw [hSpecialize f hf] at ht
      simp only [ht, eval_C, coeff_derivative, Nat.cast_zero, zero_add, mul_one] at hValue
      exact (hCoeff hValue.symm).elim
  · have hDerivativePositive : 0 < e - 1 := by omega
    obtain ⟨T, hT, hRemainder⟩ := exists_boundedSignPreservingRemainder P D (e - 1) hDerivativePositive
    refine ⟨D, T, hD, hT.trans (Nat.sub_lt he Nat.one_pos), fun f hf ↦
      ⟨hSpecialize f hf, fun t ht ↦ hRemainder f ?_ t ht⟩⟩
    rw [hSpecialize f hf, natDegree_derivative, hf]

/-- On bounded gaps where both polynomial derivatives are
positive, agreement of endpoint signs implies agreement of all attainable signs. -/
private lemma signImageOnIncreasingGaps {p q : ℝ[X]} {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hp : ∀ x ∈ Set.Ioo a b, 0 < p.derivative.eval x)
    (hq : ∀ x ∈ Set.Ioo c d, 0 < q.derivative.eval x)
    (hleft : sign (p.eval a) = sign (q.eval c)) (hright : sign (p.eval b) = sign (q.eval d)) :
    (sign ∘ p.eval) '' Set.Ioo a b = (sign ∘ q.eval) '' Set.Ioo c d := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, heq⟩ := p.exists_matchingSignInBoundedCell q hab hcd hleft hright (Or.inl ⟨hp, hq⟩) x hx
    exact ⟨y, hy, heq.symm⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, heq⟩ := q.exists_matchingSignInBoundedCell p hcd hab hleft.symm hright.symm (Or.inl ⟨hq, hp⟩) y hy
    exact ⟨x, hx, heq.symm⟩

/-- On bounded gaps with matching strict derivative signs,
the two endpoint signs determine the signs of polynomial values on the gaps. -/
private lemma signImageOnMonotoneGaps {p q : ℝ[X]} {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hdir : (∀ x ∈ Set.Ioo a b, 0 < p.derivative.eval x) ∧
          (∀ x ∈ Set.Ioo c d, 0 < q.derivative.eval x) ∨
        (∀ x ∈ Set.Ioo a b, p.derivative.eval x < 0) ∧
          (∀ x ∈ Set.Ioo c d, q.derivative.eval x < 0))
    (hleft : sign (p.eval a) = sign (q.eval c)) (hright : sign (p.eval b) = sign (q.eval d)) :
    (sign ∘ p.eval) '' Set.Ioo a b = (sign ∘ q.eval) '' Set.Ioo c d := by
  rcases hdir with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · exact signImageOnIncreasingGaps hab hcd hp hq hleft hright
  -- Reverse all signs to use the increasing case on the two decreasing gaps.
  have hpos (r : ℝ[X]) (l u : ℝ) (hd : ∀ x ∈ Set.Ioo l u, r.derivative.eval x < 0) :
      ∀ x ∈ Set.Ioo l u, 0 < (-r).derivative.eval x := by
    intro x hx
    simpa only [derivative_neg, eval_neg, neg_pos] using hd x hx
  have hleftNeg : sign ((-p).eval a) = sign ((-q).eval c) := by
    simpa only [eval_neg, Left.sign_neg] using congrArg Neg.neg hleft
  have hrightNeg : sign ((-p).eval b) = sign ((-q).eval d) := by
    simpa only [eval_neg, Left.sign_neg] using congrArg Neg.neg hright
  have hNeg := signImageOnIncreasingGaps hab hcd (hpos p a b hp) (hpos q c d hq) hleftNeg hrightNeg
  have hImage (r : ℝ[X]) (I : Set ℝ) :
      Neg.neg '' ((sign ∘ (-r).eval) '' I) = (sign ∘ r.eval) '' I := by
    rw [← Set.image_comp]
    simp only [Function.comp_def, eval_neg, Left.sign_neg, neg_neg]
  simpa only [hImage] using congrArg (Set.image Neg.neg) hNeg

/-- Outside the extreme roots, the polynomial sign is
given by the leading sign, with the degree parity factor at the left end. -/
private lemma eventuallySignsAtEnds (p : ℝ[X]) :
    (∀ᶠ x in atBot, sign (p.eval x) = sign ((-1 : ℝ) ^ p.natDegree) * sign p.leadingCoeff) ∧
      ∀ᶠ x in atTop, sign (p.eval x) = sign p.leadingCoeff := by
  refine ⟨?_, eventually_sign_eq_leadingCoeff p⟩
  simpa only [sign_pow, sign_neg (neg_one_lt_zero : (-1 : ℝ) < 0), mul_comm] using
    eventually_sign_eq_leadingCoeff_atBot p

/-- On a root-free gap of the derivative, its sign at one
sample gives the strict direction at every point of the gap. -/
private lemma derivativeSignsOnGap {p : ℝ[X]} {a b t : ℝ} (ht : t ∈ Set.Ioo a b)
    (hFree : ∀ x ∈ Set.Ioo a b, p.derivative.eval x ≠ 0) :
    ∀ x ∈ Set.Ioo a b, sign (p.derivative.eval x) = sign (p.derivative.eval t) := by
  -- Continuity on the connected gap excludes a change of sign without a root.
  exact fun _ hx ↦ isPreconnected_Ioo.sign_eq_of_continuousOn p.derivative.continuousOn hFree hx ht

/-- Matching endpoint signs and one matching derivative sign
on root-free gaps allow transfer of every sign of the adjoined polynomial. -/
private lemma existsMatchingSignOnGap {p q : ℝ[X]} {a b c d s t : ℝ}
    (hs : s ∈ Set.Ioo a b) (ht : t ∈ Set.Ioo c d)
    (hp : ∀ x ∈ Set.Ioo a b, p.derivative.eval x ≠ 0)
    (hq : ∀ x ∈ Set.Ioo c d, q.derivative.eval x ≠ 0)
    (hSample : sign (p.derivative.eval s) = sign (q.derivative.eval t))
    (hleft : sign (p.eval a) = sign (q.eval c)) (hright : sign (p.eval b) = sign (q.eval d))
    {x : ℝ} (hx : x ∈ Set.Ioo a b) : ∃ y ∈ Set.Ioo c d, sign (q.eval y) = sign (p.eval x) := by
  -- Read the common direction at the sample points before using the endpoint rule.
  have hImage := signImageOnMonotoneGaps (hs.1.trans hs.2) (ht.1.trans ht.2) ?_ hleft hright
  · have hMem : sign (p.eval x) ∈ (sign ∘ q.eval) '' Set.Ioo c d :=
      hImage ▸ Set.mem_image_of_mem (sign ∘ p.eval) hx
    exact hMem
  · have hConst := derivativeSignsOnGap hs hp
    have hConst' (z : ℝ) (hz : z ∈ Set.Ioo c d) :
        sign (q.derivative.eval z) = sign (p.derivative.eval s) :=
      (derivativeSignsOnGap ht hq z hz).trans hSample.symm
    rcases lt_or_gt_of_ne (hp s hs) with hneg | hpos
    · exact Or.inr ⟨fun z hz ↦ sign_eq_neg_one_iff.mp ((hConst z hz).trans (sign_neg hneg)),
        fun z hz ↦ sign_eq_neg_one_iff.mp ((hConst' z hz).trans (sign_neg hneg))⟩
    · exact Or.inl ⟨fun z hz ↦ sign_eq_one_iff.mp ((hConst z hz).trans (sign_pos hpos)),
        fun z hz ↦ sign_eq_one_iff.mp ((hConst' z hz).trans (sign_pos hpos))⟩

/-- A gap with no critical point contains at most one
root of the polynomial. -/
private lemma eqOfRootsInCriticalFreeGap {p : ℝ[X]} {l u x y : ℝ}
    (hFree : ∀ t ∈ Set.Ioo l u, p.derivative.eval t ≠ 0)
    (hx : x ∈ Set.Ioo l u) (hy : y ∈ Set.Ioo l u)
    (hpx : p.IsRoot x) (hpy : p.IsRoot y) : x = y := by
  -- Two roots would create a critical point strictly between them by Rolle's theorem.
  have hNoPair (a b : ℝ) (ha : a ∈ Set.Ioo l u) (hb : b ∈ Set.Ioo l u)
      (hpa : p.IsRoot a) (hpb : p.IsRoot b) : ¬ a < b := by
    intro hab
    obtain ⟨t, ht, htDeriv⟩ := exists_deriv_eq_slope p.eval hab p.continuousOn p.differentiableOn
    have htGap : t ∈ Set.Ioo l u := ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩
    have htZero : p.derivative.eval t = 0 := by
      rw [← Polynomial.deriv, htDeriv, hpa, hpb, sub_self, zero_div]
    exact hFree t htGap htZero
  exact le_antisymm (le_of_not_gt (hNoPair y x hy hx hpy hpx))
    (le_of_not_gt (hNoPair x y hx hy hpx hpy))

/-- On matched bounded critical-point-free gaps, one
polynomial has a root exactly when the other has a unique root. -/
private lemma existsUniqueMatchingRootOnGap {p q : ℝ[X]} {a b c d s t x : ℝ}
    (hs : s ∈ Set.Ioo a b) (ht : t ∈ Set.Ioo c d)
    (hp : ∀ z ∈ Set.Ioo a b, p.derivative.eval z ≠ 0)
    (hq : ∀ z ∈ Set.Ioo c d, q.derivative.eval z ≠ 0)
    (hSample : sign (p.derivative.eval s) = sign (q.derivative.eval t))
    (hleft : sign (p.eval a) = sign (q.eval c)) (hright : sign (p.eval b) = sign (q.eval d))
    (hx : x ∈ Set.Ioo a b) (hRoot : p.IsRoot x) : ∃! y, y ∈ Set.Ioo c d ∧ q.IsRoot y := by
  -- Transfer sign zero and use uniqueness on the destination gap.
  obtain ⟨y, hy, hSign⟩ := existsMatchingSignOnGap hs ht hp hq hSample hleft hright hx
  have hyRoot : q.IsRoot y := sign_eq_zero_iff.mp (hSign.trans (sign_eq_zero_iff.mpr hRoot))
  exact ⟨y, ⟨hy, hyRoot⟩, fun z hz ↦ eqOfRootsInCriticalFreeGap hq hz.1 hy hz.2 hyRoot⟩

end Polynomial

namespace Set

/-- The coefficient tests of a finite family determine the
degree and leading sign of every real specialization in the family. -/
private lemma existsDegreeAndLeadingSignTests {ι : Type*}
    (Q : Finset (Polynomial (MvPolynomial ι ℝ))) :
    ∃ tests : Finset (MvPolynomial ι ℝ), ∀ x y : ι → ℝ,
      (∀ p ∈ tests, sign (MvPolynomial.eval x p) = sign (MvPolynomial.eval y p)) →
        ∀ q ∈ Q, (q.map (MvPolynomial.eval x)).natDegree = (q.map (MvPolynomial.eval y)).natDegree ∧
          sign (q.map (MvPolynomial.eval x)).leadingCoeff =
            sign (q.map (MvPolynomial.eval y)).leadingCoeff := by
  obtain ⟨tests, h⟩ := Polynomial.exists_degreeAndLeadingSign_certificate (fun q : Q ↦ q.val)
  exact ⟨tests, fun x y hxy q hq ↦ h (MvPolynomial.eval x) (MvPolynomial.eval y) hxy ⟨q, hq⟩⟩

/-- On a branch where all specialized degrees vanish,
matching coefficient signs give the same signs at any evaluation points. -/
private lemma signsOfDegreeZeroSpecializations {ι : Type*}
    (Q : Finset (Polynomial (MvPolynomial ι ℝ))) :
    ∃ tests : Finset (MvPolynomial ι ℝ), ∀ x y : ι → ℝ,
      (∀ p ∈ tests, sign (MvPolynomial.eval x p) = sign (MvPolynomial.eval y p)) →
        (∀ q ∈ Q, (q.map (MvPolynomial.eval x)).natDegree = 0) →
        ∀ t u : ℝ, ∀ q ∈ Q, sign ((q.map (MvPolynomial.eval x)).eval t) =
          sign ((q.map (MvPolynomial.eval y)).eval u) := by
  obtain ⟨tests, hTests⟩ := existsDegreeAndLeadingSignTests Q
  refine ⟨tests, fun x y hxy hx t u q hq ↦ ?_⟩
  obtain ⟨hDeg, hSign⟩ := hTests x y hxy q hq
  have hxDeg := hx q hq
  have hyDeg := hDeg.symm.trans hxDeg
  -- Degree zero includes the zero polynomial, so both evaluations use coefficient zero.
  have hEval (p : Polynomial ℝ) (hp : p.natDegree = 0) (z : ℝ) :
      p.eval z = p.leadingCoeff := by
    rw [Polynomial.leadingCoeff, hp]
    calc
      p.eval z = (Polynomial.C (p.coeff 0)).eval z :=
        congrArg (Polynomial.eval z) (Polynomial.eq_C_of_natDegree_eq_zero hp)
      _ = p.coeff 0 := Polynomial.eval_C
  calc
    sign ((q.map (MvPolynomial.eval x)).eval t) = sign (q.map (MvPolynomial.eval x)).leadingCoeff :=
      congrArg sign (hEval _ hxDeg t)
    _ = sign (q.map (MvPolynomial.eval y)).leadingCoeff := hSign
    _ = sign ((q.map (MvPolynomial.eval y)).eval u) := (congrArg sign (hEval _ hyDeg u)).symm

/-- A finite partition detected by polynomial signs can be
refined simultaneously by finite polynomial tests on each branch. -/
private lemma existsCommonSignRefinement {ι κ : Type*} [Finite κ]
    (branch : (ι → ℝ) → κ) (relation : (ι → ℝ) → (ι → ℝ) → Prop)
    (coeffs : Finset (MvPolynomial ι ℝ))
    (hBranch : ∀ x y, (∀ p ∈ coeffs, sign (MvPolynomial.eval x p) =
      sign (MvPolynomial.eval y p)) → branch x = branch y)
    (hRefine : ∀ k, ∃ tests : Finset (MvPolynomial ι ℝ), ∀ x y,
      branch x = k → branch y = k →
        (∀ p ∈ tests, sign (MvPolynomial.eval x p) = sign (MvPolynomial.eval y p)) →
          relation x y) :
    ∃ tests : Finset (MvPolynomial ι ℝ), ∀ x y,
      (∀ p ∈ tests, sign (MvPolynomial.eval x p) = sign (MvPolynomial.eval y p)) →
        relation x y := by
  classical
  cases nonempty_fintype κ
  choose tests hTests using hRefine
  -- Keep the branch tests and every branch's finer tests in one finite family.
  refine ⟨coeffs ∪ Finset.univ.biUnion tests, fun x y hxy ↦ ?_⟩
  have hEq := hBranch x y (fun p hp ↦ hxy p (Finset.mem_union_left _ hp))
  exact hTests (branch x) x y rfl hEq.symm fun p hp ↦
    hxy p (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨branch x, Finset.mem_univ _, hp⟩))

/-- Sign tests certify strictly ordered transfer of any
finite sample between two specializations of a polynomial family. -/
private def hasOrderedSignTests {ι : Type*} (Q : Finset (Polynomial (MvPolynomial ι ℝ))) : Prop :=
  ∃ tests : Finset (MvPolynomial ι ℝ), ∀ x y : ι → ℝ,
    (∀ r ∈ tests, sign (MvPolynomial.eval x r) = sign (MvPolynomial.eval y r)) →
    ∀ S : Finset ℝ, ∃ g : ℝ → ℝ, StrictMonoOn g (↑S) ∧ ∀ t ∈ S, ∀ q ∈ Q,
      sign ((q.map (MvPolynomial.eval x)).eval t) = sign ((q.map (MvPolynomial.eval y)).eval (g t))

/-- For a positive-degree specialization of an adjoined
column, ordered transfer reduces to tests for the old family and lower-degree
representatives of the derivative and of the remainders. -/
private lemma positiveDegreeBranchSignTests {ι : Type*}
    [DecidableEq (Polynomial (MvPolynomial ι ℝ))]
    (Q : Finset (Polynomial (MvPolynomial ι ℝ))) (p : Polynomial (MvPolynomial ι ℝ))
    {N : ℕ} (e : (Polynomial (MvPolynomial ι ℝ)) → ℕ)
    (he : ∀ r ∈ insert p Q, e r ≤ N) (hp : 0 < e p)
    (hInd : ∀ R : Finset (Polynomial (MvPolynomial ι ℝ)),
      (∀ r ∈ R, r.natDegree < N) → hasOrderedSignTests (Q ∪ R)) :
    ∃ tests : Finset (MvPolynomial ι ℝ), ∀ x y : ι → ℝ,
      (∀ r ∈ insert p Q, (r.map (MvPolynomial.eval x)).natDegree = e r) →
      (∀ r ∈ insert p Q, (r.map (MvPolynomial.eval y)).natDegree = e r) →
      sign (p.map (MvPolynomial.eval x)).leadingCoeff =
        sign (p.map (MvPolynomial.eval y)).leadingCoeff →
      (∀ r ∈ tests, sign (MvPolynomial.eval x r) = sign (MvPolynomial.eval y r)) →
      ∀ S : Finset ℝ, ∃ g : ℝ → ℝ, StrictMonoOn g (↑S) ∧ ∀ t ∈ S, ∀ q ∈ insert p Q,
        sign ((q.map (MvPolynomial.eval x)).eval t) = sign ((q.map (MvPolynomial.eval y)).eval (g t)) := by
  obtain ⟨tests, h⟩ := Polynomial.specializationOrderedSignControl (insert p Q)
  refine ⟨tests, fun x y _ _ _ hxy S ↦ ?_⟩
  obtain ⟨g, hg⟩ := h x y hxy
  exact ⟨g, g.strictMono.strictMonoOn _, fun t _ ↦ hg t⟩

/-- A finite family of symbolic polynomials admits
sign tests certifying ordered transfer of every finite real sample. -/
private lemma existsFiniteSignTestsForOrderedSamples {ι : Type*}
    (Q : Finset (Polynomial (MvPolynomial ι ℝ))) : hasOrderedSignTests Q := by
  obtain ⟨tests, h⟩ := Polynomial.specializationOrderedSignControl Q
  refine ⟨tests, fun x y hxy S ↦ ?_⟩
  obtain ⟨g, hg⟩ := h x y hxy
  exact ⟨g, g.strictMono.strictMonoOn _, fun t _ ↦ hg t⟩

end Set
