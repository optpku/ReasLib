/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.MvPolynomial.Semialgebraic.Projection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Analysis.Real.Cardinality
import ReasLib.Topology.Order.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Semialgebraic selection and regularity near zero

A semialgebraic relation in finitely many real coordinates has a semialgebraic
section that meets every nonempty fiber in exactly one point. For a scalar
output, the construction samples the roots of the specialized polynomials and
the intervals between and outside those roots. It then selects the least
feasible sample.

On a sufficiently small interval to the right of zero, a semialgebraic scalar
graph satisfies a polynomial equation. A regular equation and implicit
differentiation give continuous differentiability and a semialgebraic derivative
graph, and the derivative has a constant weak sign on a smaller interval.
These results give sections whose selected coordinates are continuously
differentiable with fixed-sign derivatives of monotone absolute value.
-/

public section

open Filter SignType
open scoped Topology Polynomial

/-- A finite anchor set admits a canonical finite collection
of samples meeting each gap, including both unbounded gaps. -/
private lemma Finset.existsSampleInAnchorGap (A : Finset ℝ) {x : ℝ} (hx : x ∉ A) :
    ∃ t : ℝ, (t = 0 ∨ ∃ a ∈ A, t = a - 1 ∨ t = a + 1 ∨ ∃ b ∈ A, t = (a + b) / 2) ∧
      ∀ z ∈ Set.uIcc x t, z ∉ A := by
  classical
  let L := A.filter (· < x)
  let U := A.filter (x < ·)
  -- A gap is determined by the two neighboring anchors, when they exist.
  by_cases hL : L.Nonempty
  · let a := L.max' hL
    have ha := Finset.mem_filter.mp (L.max'_mem hL)
    have hlower (z : ℝ) (hz : z ∈ A) (hzx : z < x) : z ≤ a :=
      L.le_max' z (Finset.mem_filter.mpr ⟨hz, hzx⟩)
    by_cases hU : U.Nonempty
    · let b := U.min' hU
      have hb := Finset.mem_filter.mp (U.min'_mem hU)
      have hab : a < b := ha.2.trans hb.2
      refine ⟨(a + b) / 2, Or.inr ⟨a, ha.1, Or.inr (Or.inr ⟨b, hb.1, rfl⟩)⟩, ?_⟩
      have ht : (a + b) / 2 ∈ Set.Ioo a b := ⟨left_lt_add_div_two.mpr hab, add_div_two_lt_right.mpr hab⟩
      intro z hz hzA
      have hz' : z ∈ Set.Ioo a b := (convex_Ioo a b).ordConnected.uIcc_subset ⟨ha.2, hb.2⟩ ht hz
      rcases lt_trichotomy z x with hn | rfl | hp
      · exact hz'.1.not_ge (hlower z hzA hn)
      · exact hx hzA
      · exact hz'.2.not_ge (U.min'_le z (Finset.mem_filter.mpr ⟨hzA, hp⟩))
    · -- With no upper anchor, a point one unit above the last anchor suffices.
      refine ⟨a + 1, Or.inr ⟨a, ha.1, Or.inr (Or.inl rfl)⟩, ?_⟩
      have ht : a < a + 1 := lt_add_of_pos_right _ zero_lt_one
      intro z hz hzA
      have haz : a < z := (convex_Ioi a).ordConnected.uIcc_subset ha.2 ht hz
      rcases lt_trichotomy z x with hn | rfl | hp
      · exact haz.not_ge (hlower z hzA hn)
      · exact hx hzA
      · exact hU ⟨z, Finset.mem_filter.mpr ⟨hzA, hp⟩⟩
  · by_cases hU : U.Nonempty
    · -- With no lower anchor, use the point one unit below the first anchor.
      let b := U.min' hU
      have hb := Finset.mem_filter.mp (U.min'_mem hU)
      refine ⟨b - 1, Or.inr ⟨b, hb.1, Or.inl rfl⟩, ?_⟩
      have ht : b - 1 < b := sub_lt_self _ zero_lt_one
      intro z hz hzA
      have hzb : z < b := (convex_Iio b).ordConnected.uIcc_subset hb.2 ht hz
      rcases lt_trichotomy z x with hn | rfl | hp
      · exact hL ⟨z, Finset.mem_filter.mpr ⟨hzA, hn⟩⟩
      · exact hx hzA
      · exact hzb.not_ge (U.min'_le z (Finset.mem_filter.mpr ⟨hzA, hp⟩))
    · -- An empty anchor set has only one gap, sampled by zero.
      refine ⟨0, Or.inl rfl, fun z _ hz ↦ ?_⟩
      rcases lt_trichotomy z x with hn | rfl | hp
      · exact hL ⟨z, Finset.mem_filter.mpr ⟨hz, hn⟩⟩
      · exact hx hz
      · exact hU ⟨z, Finset.mem_filter.mpr ⟨hz, hp⟩⟩

namespace Set

/-- A finite union of semialgebraic relations is semialgebraic. -/
private lemma isSemialgebraicFinsetUnion {ι κ : Type*} [Finite ι] (indices : Finset κ)
    (S : κ → Set (ι → ℝ)) (hS : ∀ i ∈ indices, (S i).isSemialgebraic) :
    {z | ∃ i ∈ indices, z ∈ S i}.isSemialgebraic := by
  have hUnion := isSemialgebraic_iUnion (family := fun i : indices ↦ S i)
    (fun i ↦ hS i i.property)
  convert hUnion using 1
  ext z
  simp only [mem_ofPred_eq, mem_iUnion]
  exact ⟨fun ⟨i, hi, hz⟩ ↦ ⟨⟨i, hi⟩, hz⟩, fun ⟨i, hz⟩ ↦ ⟨i, i.property, hz⟩⟩

/-- Specialize the base variables of a real polynomial,
leaving its last real coordinate as an ordinary polynomial variable. -/
@[expose] noncomputable def specializeScalar {ι : Type*} (x : ι → ℝ)
    (p : MvPolynomial (ι ⊕ Unit) ℝ) : ℝ[X] :=
  MvPolynomial.eval₂ Polynomial.C (Sum.elim (Polynomial.C ∘ x) (fun _ ↦ Polynomial.X)) p

/-- Evaluating a scalar specialization agrees with
evaluating the original multivariate polynomial on the combined tuple. -/
lemma evalSpecializeScalar {ι : Type*} (x : ι → ℝ) (p : MvPolynomial (ι ⊕ Unit) ℝ) (t : ℝ) :
    (specializeScalar x p).eval t = MvPolynomial.eval (Sum.elim x (fun _ ↦ t)) p := by
  -- Evaluating after specialization fixes the coefficients and evaluates the free variable.
  rw [specializeScalar, ← Polynomial.coe_evalRingHom, MvPolynomial.eval₂_comp_left]
  have hc : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℝ := by
    ext a
    exact Polynomial.eval_C
  have hv : (Polynomial.evalRingHom t) ∘ Sum.elim (Polynomial.C ∘ x) (fun _ : Unit ↦ Polynomial.X) =
      Sum.elim x (fun _ ↦ t) := by
    funext i
    cases i with
    | inl i => exact Polynomial.eval_C
    | inr i => exact Polynomial.eval_X
  rw [hc, hv, MvPolynomial.eval₂_id]

/-- Only nonzero specialized polynomials contribute
roots to the arrangement of a unary fiber. -/
private def scalarRoots {ι : Type*} (Q : Finset (MvPolynomial (ι ⊕ Unit) ℝ)) (x : ι → ℝ) : Set ℝ :=
  {t | ∃ p ∈ Q, specializeScalar x p ≠ 0 ∧ (specializeScalar x p).eval t = 0}

/-- The roots of the nonzero specializations form a
finite set in every unary fiber. -/
private lemma finiteScalarRoots {ι : Type*} (Q : Finset (MvPolynomial (ι ⊕ Unit) ℝ)) (x : ι → ℝ) :
    (scalarRoots Q x).Finite := by
  classical
  -- A nonzero specialization contributes only finitely many real roots.
  have hFinite (p : ↥Q) : {t | specializeScalar x p.val ≠ 0 ∧
      (specializeScalar x p.val).eval t = 0}.Finite := by
    by_cases hp : specializeScalar x p.val = 0
    · simpa only [hp, ne_eq, not_true_eq_false, false_and, ofPred_false] using
        (finite_empty : (∅ : Set ℝ).Finite)
    · exact (Polynomial.finite_setOfPred_isRoot hp).subset (fun _ h ↦ h.2)
  exact (finite_iUnion hFinite).subset (fun t ⟨p, hp, hn, ht⟩ ↦
    Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hn, ht⟩)

/-- The scalar-root relation is semialgebraic, even
where some specializations vanish identically. -/
private lemma isSemialgebraicScalarRoots {ι : Type*} [Finite ι]
    (Q : Finset (MvPolynomial (ι ⊕ Unit) ℝ)) :
    {z : ι ⊕ Unit → ℝ | z (Sum.inr ()) ∈ scalarRoots Q (z ∘ Sum.inl)}.isSemialgebraic := by
  classical
  -- A nonzero specialization has some point with nonvanishing evaluation.
  let e : ι ⊕ Unit → (ι ⊕ Unit) ⊕ Unit := Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
  have hNonzero (p : MvPolynomial (ι ⊕ Unit) ℝ) :
      {z : ι ⊕ Unit → ℝ | specializeScalar (z ∘ Sum.inl) p ≠ 0}.isSemialgebraic := by
    have he : {z : ι ⊕ Unit → ℝ | specializeScalar (z ∘ Sum.inl) p ≠ 0} =
        {z | ∃ t : ℝ, MvPolynomial.eval (Sum.elim (z ∘ Sum.inl) (fun _ ↦ t)) p ≠ 0} := by
      ext z
      simp only [mem_ofPred_eq, ← evalSpecializeScalar]
      constructor
      · intro h
        by_contra! heq
        exact h (Polynomial.funext fun t ↦ (heq t).trans Polynomial.eval_zero.symm)
      · rintro ⟨t, ht⟩ heq
        exact ht (heq ▸ Polynomial.eval_zero)
    rw [he]
    refine isSemialgebraicExistsScalar ?_
    have h := isSemialgebraic_compl (isSemialgebraicEval_eq (MvPolynomial.rename e p) 0)
    convert h using 1
    ext z
    simp only [mem_ofPred_eq, mem_compl_iff, map_zero, MvPolynomial.eval_rename]
    have hw : Sum.elim ((z ∘ Sum.inl) ∘ Sum.inl) (fun _ ↦ z (Sum.inr ())) = z ∘ e := by
      funext i
      cases i with
      | inl i => rfl
      | inr i =>
        cases i
        rfl
    rw [hw]
  have hRoot (p : MvPolynomial (ι ⊕ Unit) ℝ) :
      {z : ι ⊕ Unit → ℝ | (specializeScalar (z ∘ Sum.inl) p).eval (z (Sum.inr ())) = 0
        }.isSemialgebraic := by
    convert isSemialgebraicEval_eq p 0 using 1
    ext z
    simp only [mem_ofPred_eq, map_zero, evalSpecializeScalar]
    have hw : Sum.elim (z ∘ Sum.inl) (fun _ ↦ z (Sum.inr ())) = z := by
      funext i
      cases i with
      | inl i => rfl
      | inr i =>
        cases i
        rfl
    rw [hw]
  exact isSemialgebraicFinsetUnion Q
    (fun p ↦ {z | specializeScalar (z ∘ Sum.inl) p ≠ 0 ∧
      (specializeScalar (z ∘ Sum.inl) p).eval (z (Sum.inr ())) = 0})
    (fun p _ ↦ isSemialgebraic_binary (hNonzero p) (hRoot p) And)

/-- Anchors, their midpoints, one-unit offsets and zero
form a finite sampling set whenever the anchor set is finite. -/
private def anchorSamples (A : Set ℝ) : Set ℝ :=
  {t | t = 0 ∨ t ∈ A ∨ t + 1 ∈ A ∨ t - 1 ∈ A ∨ ∃ s ∈ A, 2 * t - s ∈ A}

/-- The candidates come from finitely many anchor pairs. -/
private lemma finiteAnchorSamples {A : Set ℝ} (hA : A.Finite) : (anchorSamples A).Finite := by
  -- Bound the sample set by the union of the images of at most two anchors.
  refine ((finite_singleton 0).union (hA.union ((hA.image (· - 1)).union
    ((hA.image (· + 1)).union (hA.image2 (fun a b ↦ (a + b) / 2) hA))))).subset ?_
  rintro t (rfl | ht | ht | ht | ⟨a, ha, ht⟩)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ht)
  · refine Or.inr (Or.inr (Or.inl ⟨t + 1, ht, ?_⟩))
    ring
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨t - 1, ht, ?_⟩)))
    ring
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨a, ha, 2 * t - a, ht, ?_⟩)))
    ring

/-- Taking anchor samples of a semialgebraic
scalar relation preserves semialgebraicity. -/
private lemma isSemialgebraicAnchorSamples {ι : Type*} [Finite ι] {A : (ι → ℝ) → Set ℝ}
    (hA : {z : ι ⊕ Unit → ℝ | z (Sum.inr ()) ∈ A (z ∘ Sum.inl)}.isSemialgebraic) :
    {z : ι ⊕ Unit → ℝ | z (Sum.inr ()) ∈ anchorSamples (A (z ∘ Sum.inl))}.isSemialgebraic := by
  let t : MvPolynomial (ι ⊕ Unit) ℝ := MvPolynomial.X (Sum.inr ())
  have hZero : {z : ι ⊕ Unit → ℝ | z (Sum.inr ()) = 0}.isSemialgebraic := by
    simpa only [t, MvPolynomial.eval_X, map_zero] using isSemialgebraicEval_eq t 0
  have hPlus : {z : ι ⊕ Unit → ℝ | z (Sum.inr ()) + 1 ∈ A (z ∘ Sum.inl)}.isSemialgebraic := by
    convert isSemialgebraicScalarPullback (P := fun z u ↦ u ∈ A z) hA Sum.inl (t + 1) using 1
    ext z
    simp only [mem_ofPred_eq, map_add, map_one, t, MvPolynomial.eval_X]
  have hMinus : {z : ι ⊕ Unit → ℝ | z (Sum.inr ()) - 1 ∈ A (z ∘ Sum.inl)}.isSemialgebraic := by
    convert isSemialgebraicScalarPullback (P := fun z u ↦ u ∈ A z) hA Sum.inl (t - 1) using 1
    ext z
    simp only [mem_ofPred_eq, map_sub, map_one, t, MvPolynomial.eval_X]
  -- A midpoint can be detected by testing an anchor and its reflection about the midpoint.
  have hMid : {z : ι ⊕ Unit → ℝ | ∃ s ∈ A (z ∘ Sum.inl),
      2 * z (Sum.inr ()) - s ∈ A (z ∘ Sum.inl)}.isSemialgebraic := by
    refine isSemialgebraicExistsScalar ?_
    let t' : MvPolynomial ((ι ⊕ Unit) ⊕ Unit) ℝ := MvPolynomial.X (Sum.inl (Sum.inr ()))
    let s : MvPolynomial ((ι ⊕ Unit) ⊕ Unit) ℝ := MvPolynomial.X (Sum.inr ())
    have hLeft := isSemialgebraicScalarPullback (P := fun z u ↦ u ∈ A z) hA (Sum.inl ∘ Sum.inl) s
    have hRight := isSemialgebraicScalarPullback (P := fun z u ↦ u ∈ A z) hA
      (Sum.inl ∘ Sum.inl) (2 * t' - s)
    simpa only [t', s, map_sub, map_mul, map_ofNat, MvPolynomial.eval_X, Function.comp_assoc,
      Function.comp_apply, mem_ofPred_eq] using isSemialgebraic_binary hLeft hRight And
  exact isSemialgebraic_binary hZero
    (isSemialgebraic_binary hA (isSemialgebraic_binary hPlus
      (isSemialgebraic_binary hMinus hMid Or) Or) Or) Or

/-- Sampling the roots and gaps of the specialized
polynomials meets every inhabited fiber of a set described by those signs. -/
private lemma existsScalarSampleInFiber {ι : Type*} (Q : Finset (MvPolynomial (ι ⊕ Unit) ℝ))
    (x : ι → ℝ) (t : ℝ) :
    ∃ u ∈ anchorSamples (scalarRoots Q x), ∀ p ∈ Q,
      sign ((specializeScalar x p).eval t) = sign ((specializeScalar x p).eval u) := by
  classical
  by_cases ht : t ∈ scalarRoots Q x
  · exact ⟨t, Or.inr (Or.inl ht), fun _ _ ↦ rfl⟩
  -- A root-free interval gives a constant sign for each nonzero specialization.
  have hA := finiteScalarRoots Q x
  obtain ⟨u, hu, hGap⟩ := hA.toFinset.existsSampleInAnchorGap
    (fun ht' ↦ ht (hA.mem_toFinset.mp ht'))
  refine ⟨u, ?_, fun p hp ↦ ?_⟩
  · rcases hu with rfl | ⟨a, ha, rfl | rfl | ⟨b, hb, rfl⟩⟩
    · exact Or.inl rfl
    · refine Or.inr (Or.inr (Or.inl ?_))
      rw [sub_add_cancel]
      exact hA.mem_toFinset.mp ha
    · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
      rw [add_sub_cancel_right]
      exact hA.mem_toFinset.mp ha
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨a, hA.mem_toFinset.mp ha, ?_⟩)))
      have he : 2 * ((a + b) / 2) - a = b := by ring
      exact he.symm ▸ hA.mem_toFinset.mp hb
  · by_cases hz : specializeScalar x p = 0
    · rw [hz, Polynomial.eval_zero, Polynomial.eval_zero]
    · exact isPreconnected_uIcc.sign_eq_of_continuousOn (specializeScalar x p).continuousOn
        (fun r hr he ↦ hGap r hr (hA.mem_toFinset.mpr ⟨p, hp, hz, he⟩))
        left_mem_uIcc right_mem_uIcc

/-- The least element of a scalar fiber, whenever it
exists, has a semialgebraic graph. -/
private lemma isSemialgebraicLeastScalar {ι : Type*} [Finite ι]
    {P : (ι → ℝ) → ℝ → Prop}
    (hP : {z : ι ⊕ Unit → ℝ | P (z ∘ Sum.inl) (z (Sum.inr ()))}.isSemialgebraic) :
    {z : ι ⊕ Unit → ℝ | P (z ∘ Sum.inl) (z (Sum.inr ())) ∧
      ∀ u, P (z ∘ Sum.inl) u → z (Sum.inr ()) ≤ u}.isSemialgebraic := by
  -- Compare the chosen point with every point in the same fiber.
  let t : MvPolynomial ((ι ⊕ Unit) ⊕ Unit) ℝ := MvPolynomial.X (Sum.inl (Sum.inr ()))
  let u : MvPolynomial ((ι ⊕ Unit) ⊕ Unit) ℝ := MvPolynomial.X (Sum.inr ())
  have hCompare : {z : ι ⊕ Unit → ℝ | ∀ u, P (z ∘ Sum.inl) u → z (Sum.inr ()) ≤ u
      }.isSemialgebraic := by
    refine isSemialgebraicForallScalar ?_
    have hPoint := isSemialgebraicScalarPullback (P := P) hP (Sum.inl ∘ Sum.inl) u
    simpa only [t, u, MvPolynomial.eval_X, Function.comp_assoc, Function.comp_apply,
      mem_ofPred_eq] using isSemialgebraic_binary hPoint (isSemialgebraicEval_le t u) (· → ·)
  exact isSemialgebraic_binary hP hCompare And

/-- A semialgebraic relation with a single real output
admits a semialgebraic subrelation meeting every inhabited fiber in one point. -/
private lemma existsSemialgebraicScalarSection {ι : Type*} [Finite ι]
    {S : Set (ι ⊕ Unit → ℝ)} (hS : S.isSemialgebraic) :
    ∃ T : Set (ι ⊕ Unit → ℝ), T ⊆ S ∧ T.isSemialgebraic ∧ ∀ x : ι → ℝ,
      (∃ t : ℝ, Sum.elim x (fun _ ↦ t) ∈ S) → ∃! t : ℝ, Sum.elim x (fun _ ↦ t) ∈ T := by
  classical
  obtain ⟨polys, hFinite, hStable⟩ := isSemialgebraic_iff_finite_sign_support.mp hS
  let Q := hFinite.toFinset
  have hQ (x y : _)
      (h : ∀ p ∈ Q, sign (MvPolynomial.eval x p) = sign (MvPolynomial.eval y p)) :
      x ∈ S ↔ y ∈ S :=
    hStable x y fun p hp ↦ h p (hFinite.mem_toFinset.mpr hp)
  let P (x : ι → ℝ) (t : ℝ) := Sum.elim x (fun _ ↦ t) ∈ S ∧
    t ∈ anchorSamples (scalarRoots Q x)
  let T : Set (ι ⊕ Unit → ℝ) := {z | P (z ∘ Sum.inl) (z (Sum.inr ())) ∧
    ∀ u, P (z ∘ Sum.inl) u → z (Sum.inr ()) ≤ u}
  have hSplit (z : ι ⊕ Unit → ℝ) : Sum.elim (z ∘ Sum.inl) (fun _ ↦ z (Sum.inr ())) = z := by
    funext i
    cases i with
    | inl i => rfl
    | inr i =>
      cases i
      rfl
  have hPSemialgebraic : {z : ι ⊕ Unit → ℝ | P (z ∘ Sum.inl) (z (Sum.inr ()))
      }.isSemialgebraic := by
    simpa only [P, hSplit, mem_ofPred_eq] using
      isSemialgebraic_binary (P := fun z ↦ z ∈ S) hS (isSemialgebraicAnchorSamples (isSemialgebraicScalarRoots Q)) And
  -- Choose a minimum from finitely many feasible sign-cell
  -- representatives instead of constructing extrema of open-ended intervals.
  refine ⟨T, fun z hz ↦ ?_, isSemialgebraicLeastScalar (P := P) hPSemialgebraic, ?_⟩
  · have hP : P (z ∘ Sum.inl) (z (Sum.inr ())) := hz.1
    exact hSplit z ▸ hP.1
  · rintro x ⟨t, ht⟩
    obtain ⟨u, hu, hsign⟩ := existsScalarSampleInFiber Q x t
    have hStable (p : MvPolynomial (ι ⊕ Unit) ℝ) (hp : p ∈ Q) :
        sign (MvPolynomial.eval (Sum.elim x (fun _ ↦ t)) p) =
          sign (MvPolynomial.eval (Sum.elim x (fun _ ↦ u)) p) := by
      simpa only [evalSpecializeScalar] using hsign p hp
    have huS : Sum.elim x (fun _ ↦ u) ∈ S := (hQ _ _ hStable).mp ht
    have hf : {s | P x s}.Finite :=
      (finiteAnchorSamples (finiteScalarRoots Q x)).subset (fun _ hs ↦ hs.2)
    obtain ⟨v, hv, hmin⟩ := Set.exists_min_image {s | P x s} id hf ⟨u, huS, hu⟩
    refine ⟨v, ⟨hv, hmin⟩, fun w hw ↦ ?_⟩
    exact le_antisymm (hw.2 v hv) (hmin w hw.1)

/-- A semialgebraic relation admits a semialgebraic
subrelation meeting each inhabited finite-coordinate fiber in exactly one point. -/
lemma existsSemialgebraicSection {ι κ : Type*} [Finite ι] [Finite κ]
    {S : Set (ι ⊕ κ → ℝ)} (hS : S.isSemialgebraic) :
    ∃ T : Set (ι ⊕ κ → ℝ), T ⊆ S ∧ T.isSemialgebraic ∧ ∀ x : ι → ℝ,
      (∃ w : κ → ℝ, Sum.elim x w ∈ S) → ∃! w : κ → ℝ, Sum.elim x w ∈ T := by
  classical
  suffices h : ∀ β : Type _, ∀ [Finite β], ∀ S : Set (ι ⊕ β → ℝ), S.isSemialgebraic →
      ∃ T : Set (ι ⊕ β → ℝ), T ⊆ S ∧ T.isSemialgebraic ∧ ∀ x : ι → ℝ,
        (∃ w : β → ℝ, Sum.elim x w ∈ S) → ∃! w : β → ℝ, Sum.elim x w ∈ T from h κ S hS
  intro β inst
  refine Finite.induction_empty_option
    (P := fun β ↦ ∀ [Finite β], ∀ S : Set (ι ⊕ β → ℝ), S.isSemialgebraic →
      ∃ T : Set (ι ⊕ β → ℝ), T ⊆ S ∧ T.isSemialgebraic ∧ ∀ x : ι → ℝ,
        (∃ w : β → ℝ, Sum.elim x w ∈ S) → ∃! w : β → ℝ, Sum.elim x w ∈ T) ?_ ?_ ?_ β
  · -- Relabeling the output coordinates preserves subrelations and unique witnesses.
    intro α β e ih _ S hS
    have hFinite : Finite α := Finite.of_equiv β e.symm
    let split := Equiv.sumCongr (Equiv.refl ι) e
    let S' := (fun z : ι ⊕ α → ℝ ↦ z ∘ split.symm) ⁻¹' S
    obtain ⟨T', hSub, hT', hUnique⟩ := ih S' ((isSemialgebraic_preimage_iff split.symm S).mpr hS)
    let T := (fun z : ι ⊕ β → ℝ ↦ z ∘ split) ⁻¹' T'
    have hRoundTrip (z : ι ⊕ β → ℝ) : (z ∘ split) ∘ split.symm = z := by
      rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
    refine ⟨T, fun z hz ↦ ?_, (isSemialgebraic_preimage_iff split T').mpr hT', ?_⟩
    · exact hRoundTrip z ▸ hSub hz
    · rintro x ⟨w, hw⟩
      have hCompat (y : β → ℝ) : Sum.elim x y ∘ split = Sum.elim x (y ∘ e) := by
        funext i
        cases i with
        | inl i => rfl
        | inr i => rfl
      have hw' : Sum.elim x (w ∘ e) ∈ S' := by
        change Sum.elim x (w ∘ e) ∘ split.symm ∈ S
        rwa [← hCompat, hRoundTrip]
      obtain ⟨w', hw', hW⟩ := hUnique x ⟨w ∘ e, hw'⟩
      have heq : (w' ∘ e.symm) ∘ e = w' := by
        rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
      refine ⟨w' ∘ e.symm, ?_, fun v hv ↦ ?_⟩
      · change Sum.elim x (w' ∘ e.symm) ∘ split ∈ T'
        rwa [hCompat, heq]
      · have hv' : Sum.elim x (v ∘ e) ∈ T' := by
          rw [← hCompat]
          exact hv
        have hev : v ∘ e = w' := hW _ hv'
        funext i
        exact (congrArg v (e.apply_symm_apply i).symm).trans (congrFun hev (e.symm i))
  · -- An empty block has a unique valuation.
    intro _ S hS
    exact ⟨S, Subset.rfl, hS, fun x ⟨w, hw⟩ ↦ ⟨w, hw, fun _ _ ↦ Subsingleton.elim _ _⟩⟩
  · intro β _ ih _ S hS
    -- Select the shorter prefix on its projected domain, then choose the last scalar.
    let e : (ι ⊕ β) ⊕ Unit ≃ ι ⊕ Option β :=
      (Equiv.sumAssoc ι β Unit).trans
        (Equiv.sumCongr (Equiv.refl ι) (Equiv.optionEquivSumPUnit.{0} β).symm)
    let S' := (fun z : (ι ⊕ β) ⊕ Unit → ℝ ↦ z ∘ e.symm) ⁻¹' S
    have hS' := (isSemialgebraic_preimage_iff e.symm S).mpr hS
    let D : Set (ι ⊕ β → ℝ) := {z | ∃ t : ℝ, Sum.elim z (fun _ ↦ t) ∈ S'}
    have hD : D.isSemialgebraic := by
      refine isSemialgebraicExistsScalar ?_
      convert hS' using 1
      ext z
      have he : Sum.elim (z ∘ Sum.inl) (fun _ ↦ z (Sum.inr ())) = z := by
        funext i
        cases i with
        | inl i => rfl
        | inr i =>
          cases i
          rfl
      rw [mem_ofPred_eq, he]
    obtain ⟨V, hV, hVS, hVunique⟩ := ih D hD
    obtain ⟨W, hW, hWS, hWunique⟩ := existsSemialgebraicScalarSection hS'
    let B : Set ((ι ⊕ β) ⊕ Unit → ℝ) := {z | z ∈ W ∧ z ∘ Sum.inl ∈ V}
    have hB : B.isSemialgebraic := by
      have hLift := isSemialgebraic_preimage_polynomial hVS (MvPolynomial.X ∘ Sum.inl :
        ι ⊕ β → MvPolynomial ((ι ⊕ β) ⊕ Unit) ℝ)
      simpa only [B, Function.comp_def, MvPolynomial.eval_X, mem_preimage, mem_ofPred_eq] using
        isSemialgebraic_binary (P := fun z ↦ z ∈ W) hWS hLift And
    let T := (fun z : ι ⊕ Option β → ℝ ↦ z ∘ e) ⁻¹' B
    have hRoundTrip (z : ι ⊕ Option β → ℝ) : (z ∘ e) ∘ e.symm = z := by
      rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
    have hCompat (x : ι → ℝ) (w : Option β → ℝ) : Sum.elim x w ∘ e =
        Sum.elim (Sum.elim x (w ∘ some)) (fun _ ↦ w none) := by
      funext i
      rcases i with (i | i) | i
      · rfl
      · rfl
      · cases i
        rfl
    refine ⟨T, fun z hz ↦ ?_, (isSemialgebraic_preimage_iff e B).mpr hB, ?_⟩
    · have hzW : z ∘ e ∈ W := hz.1
      exact hRoundTrip z ▸ hW hzW
    · rintro x ⟨w, hw⟩
      have hw' : Sum.elim (Sum.elim x (w ∘ some)) (fun _ ↦ w none) ∈ S' := by
        change Sum.elim (Sum.elim x (w ∘ some)) (fun _ ↦ w none) ∘ e.symm ∈ S
        rwa [← hCompat, hRoundTrip]
      obtain ⟨y, hy, hY⟩ := hVunique x ⟨w ∘ some, w none, hw'⟩
      obtain ⟨t, ht, hTunique⟩ := hWunique (Sum.elim x y) (hV hy)
      refine ⟨fun k ↦ k.elim t y, ?_, fun w' hw' ↦ ?_⟩
      · have hs : Sum.elim x (fun k : Option β ↦ k.elim t y) ∘ e ∈ B := by
          rw [hCompat]
          exact ⟨ht, hy⟩
        exact hs
      · have hwB : Sum.elim x w' ∘ e ∈ B := hw'
        rw [hCompat] at hwB
        have heY : w' ∘ some = y := hY _ hwB.2
        have heT : w' none = t := hTunique _ (heY ▸ hwB.1)
        funext j
        cases j with
        | none => exact heT
        | some j => exact congrFun heY j

/-- The graph of a scalar function restricted to a set,
in separate real input and output coordinates. -/
@[expose] def scalarGraphOn (f : ℝ → ℝ) (s : Set ℝ) : Set (Unit ⊕ Unit → ℝ) :=
  {z | z (Sum.inl ()) ∈ s ∧ z (Sum.inr ()) = f (z (Sum.inl ()))}

/-- A polynomial in the coordinates of a section of
a semialgebraic relation has a semialgebraic graph over an open interval. -/
private lemma isSemialgebraicSectionPolynomial {κ : Type*} [Finite κ]
    {T : Set (Unit ⊕ κ → ℝ)} (hT : T.isSemialgebraic) (f : ℝ → κ → ℝ) (l u : ℝ)
    (hf : ∀ t ∈ Ioo l u, Sum.elim (fun _ ↦ t) (f t) ∈ T)
    (hu : ∀ t ∈ Ioo l u, ∀ w : κ → ℝ, Sum.elim (fun _ ↦ t) w ∈ T → w = f t)
    (p : MvPolynomial κ ℝ) : (scalarGraphOn (fun t ↦ MvPolynomial.eval (f t) p) (Ioo l u)).isSemialgebraic := by
  -- Project the chosen tuple after recording its polynomial evaluation.
  let e : Unit ⊕ κ → (Unit ⊕ Unit) ⊕ κ := Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
  let inGraph : Set ((Unit ⊕ Unit) ⊕ κ → ℝ) := (fun z ↦ z ∘ e) ⁻¹' T
  have hGraph : inGraph.isSemialgebraic := by
    simpa only [inGraph, Function.comp_def, MvPolynomial.eval_X] using
      isSemialgebraic_preimage_polynomial hT (MvPolynomial.X ∘ e)
  let val : MvPolynomial ((Unit ⊕ Unit) ⊕ κ) ℝ := MvPolynomial.X (Sum.inl (Sum.inr ()))
  let coord : MvPolynomial ((Unit ⊕ Unit) ⊕ κ) ℝ := MvPolynomial.rename Sum.inr p
  have hProjected := isSemialgebraic_exists_block
    (isSemialgebraic_binary hGraph (isSemialgebraicEval_eq val coord) And)
  let t : MvPolynomial (Unit ⊕ Unit) ℝ := MvPolynomial.X (Sum.inl ())
  have hInterval : {z : Unit ⊕ Unit → ℝ | z (Sum.inl ()) ∈ Ioo l u}.isSemialgebraic := by
    simpa only [mem_Ioo, mem_ofPred_eq, t, MvPolynomial.eval_C, MvPolynomial.eval_X] using
      isSemialgebraic_binary (isSemialgebraicEval_lt (MvPolynomial.C l) t)
        (isSemialgebraicEval_lt t (MvPolynomial.C u)) And
  convert isSemialgebraic_binary hInterval hProjected And using 1
  ext z
  simp only [scalarGraphOn, mem_ofPred_eq, inGraph, mem_preimage, val, coord,
    MvPolynomial.eval_X, MvPolynomial.eval_rename, Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  refine and_congr_right fun hz ↦ ?_
  have hRelabel (w : κ → ℝ) : Sum.elim z w ∘ e = Sum.elim (fun _ ↦ z (Sum.inl ())) w := by
    funext j
    cases j with
    | inl j =>
      cases j
      rfl
    | inr j => rfl
  constructor
  · intro h
    let w := f (z (Sum.inl ()))
    have hw : Sum.elim z w ∘ e ∈ T := by
      rw [hRelabel]
      exact hf _ hz
    exact ⟨w, hw, h⟩
  · rintro ⟨w, hw, h⟩
    have hTuple := Eq.mp (congrArg (· ∈ T) (hRelabel w)) hw
    exact h.trans (congrArg (fun y ↦ MvPolynomial.eval y p) (hu _ hz w hTuple))

/-- A polynomial that is identically zero or nonzero
at the test point has locally constant sign there. -/
private lemma eventuallySignEqOfNonroot {p : ℝ[X]} {t : ℝ}
    (h : p = 0 ∨ p.eval t ≠ 0) : ∀ᶠ u in 𝓝 t, sign (p.eval t) = sign (p.eval u) := by
  -- For a nonzero value, use the open strict half-line containing the value.
  rcases h with rfl | hn
  · refine Eventually.of_forall fun u ↦ ?_
    rw [Polynomial.eval_zero, Polynomial.eval_zero]
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · have hOpen : {u | p.eval u < 0} ∈ 𝓝 t := (isOpen_lt p.continuous continuous_const).mem_nhds hneg
    exact Filter.Eventually.mono hOpen fun _ hu ↦ (sign_neg hneg).trans (sign_neg hu).symm
  · have hOpen : {u | 0 < p.eval u} ∈ 𝓝 t := (isOpen_lt continuous_const p.continuous).mem_nhds hpos
    exact Filter.Eventually.mono hOpen fun _ hu ↦ (sign_pos hpos).trans (sign_pos hu).symm

/-- A unary semialgebraic set has finite frontier. -/
private lemma finiteFrontierOfSemialgebraic {S : Set (Unit → ℝ)} (hS : S.isSemialgebraic) :
    (frontier ((fun t : ℝ ↦ fun _ : Unit ↦ t) ⁻¹' S)).Finite := by
  classical
  obtain ⟨polys, hFinite, hStable⟩ := isSemialgebraic_iff_finite_sign_support.mp hS
  let Q := hFinite.toFinset
  have hQ (x y : _)
      (h : ∀ p ∈ Q, sign (MvPolynomial.eval x p) = sign (MvPolynomial.eval y p)) :
      x ∈ S ↔ y ∈ S :=
    hStable x y fun p hp ↦ h p (hFinite.mem_toFinset.mpr hp)
  let embed : Unit → Unit ⊕ Unit := Sum.inr
  let lift : MvPolynomial Unit ℝ →ₐ[ℝ] MvPolynomial (Unit ⊕ Unit) ℝ := MvPolynomial.rename embed
  let Q' := Q.image lift
  let x : Unit → ℝ := fun _ ↦ 0
  have hEval (p : MvPolynomial Unit ℝ) (t : ℝ) :
      (specializeScalar x (lift p)).eval t = MvPolynomial.eval (fun _ ↦ t) p := by
    simp only [evalSpecializeScalar, lift, MvPolynomial.eval_rename, Function.comp_def, embed, Sum.elim_inr]
  refine (finiteScalarRoots Q' x).subset ?_
  intro t hFrontier
  by_contra ht
  have hSign (p : ↥Q) : ∀ᶠ u in 𝓝 t,
      sign (MvPolynomial.eval (fun _ ↦ t) p.val) = sign (MvPolynomial.eval (fun _ ↦ u) p.val) := by
    have h := eventuallySignEqOfNonroot (p := specializeScalar x (lift p.val)) (t := t)
    have hNonroot : specializeScalar x (lift p.val) = 0 ∨
        (specializeScalar x (lift p.val)).eval t ≠ 0 := by
      by_cases hz : specializeScalar x (lift p.val) = 0
      · exact Or.inl hz
      · exact Or.inr fun hRoot ↦ ht ⟨lift p.val, Finset.mem_image_of_mem lift p.property, hz, hRoot⟩
    simpa only [hEval] using h hNonroot
  -- Away from the finitely many roots, membership is constant on a neighborhood.
  have hLocal := (eventually_all.mpr hSign).mono fun u hu ↦ hQ _ _ (fun p hp ↦ hu ⟨p, hp⟩)
  let shadow := (fun t : ℝ ↦ fun _ : Unit ↦ t) ⁻¹' S
  by_cases hm : t ∈ shadow
  · have hN : shadow ∈ 𝓝 t := hLocal.mono fun _ hu ↦ hu.mp hm
    exact (mem_frontier_iff_notMem_interior hm).mp hFrontier (mem_interior_iff_mem_nhds.mpr hN)
  · have hN : shadowᶜ ∈ 𝓝 t := hLocal.mono fun _ hu h ↦ hm (hu.mpr h)
    have hFrontier' : t ∈ frontier shadowᶜ := by rwa [frontier_compl]
    exact (mem_frontier_iff_notMem_interior hm).mp hFrontier' (mem_interior_iff_mem_nhds.mpr hN)

/-- Membership in a unary semialgebraic set is constant on some positive interval
next to zero. -/
lemma existsPositiveIntervalDecidingMembership {S : Set (Unit → ℝ)}
    (hS : S.isSemialgebraic) : ∃ η : ℝ, 0 < η ∧
      ((∀ t ∈ Ioo 0 η, (fun _ ↦ t) ∈ S) ∨ (∀ t ∈ Ioo 0 η, (fun _ ↦ t) ∉ S)) := by
  let A := (fun t : ℝ ↦ fun _ : Unit ↦ t) ⁻¹' S
  have hFinite : (frontier A).Finite := finiteFrontierOfSemialgebraic hS
  -- The finitely many frontier points other than zero stay away from a small right interval.
  have hClosed := (hFinite.sdiff (t := ({0} : Set ℝ))).isClosed
  have hNear : (frontier A \ {0})ᶜ ∈ 𝓝 (0 : ℝ) :=
    hClosed.isOpen_compl.mem_nhds (fun h ↦ h.2 rfl)
  obtain ⟨η, hη, hWindow⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (nhdsWithin_le_nhds hNear : (frontier A \ {0})ᶜ ∈ 𝓝[>] (0 : ℝ))
  have hCover : Ioo 0 η ⊆ interior A ∪ interior Aᶜ := by
    rw [← compl_frontier_eq_union_interior]
    intro t ht hFrontier
    exact hWindow ht ⟨hFrontier, ht.1.ne'⟩
  have hDisjoint : Disjoint (interior A) (interior Aᶜ) :=
    Disjoint.mono interior_subset interior_subset disjoint_compl_right
  refine ⟨η, hη, ?_⟩
  exact (isPreconnected_Ioo.subset_or_subset isOpen_interior isOpen_interior hDisjoint hCover).imp
    (fun h t ht ↦ interior_subset (s := A) (h ht))
    (fun h t ht ↦ interior_subset (s := Aᶜ) (h ht))

/-- On a semialgebraic scalar graph, each graph point
lies on a nonzero specialization of one of the finitely many test polynomials. -/
private lemma memScalarRootsOfGraph {f : ℝ → ℝ} {s : Set ℝ}
    {Q : Finset (MvPolynomial (Unit ⊕ Unit) ℝ)}
    (hQ : ∀ x y, (∀ p ∈ Q, sign (MvPolynomial.eval x p) = sign (MvPolynomial.eval y p)) →
      (x ∈ scalarGraphOn f s ↔ y ∈ scalarGraphOn f s)) {t : ℝ} (ht : t ∈ s) :
    f t ∈ scalarRoots Q (fun _ ↦ t) := by
  classical
  by_contra hRoot
  let specialize (p : MvPolynomial (Unit ⊕ Unit) ℝ) := specializeScalar (fun _ ↦ t) p
  -- Without a root, every column has constant sign on a neighborhood of the graph value.
  have hSign (p : ↥Q) : ∀ᶠ u in 𝓝 (f t),
      sign ((specialize p).eval (f t)) = sign ((specialize p).eval u) := by
    by_cases hp : specialize p = 0
    · exact eventuallySignEqOfNonroot (Or.inl hp)
    have hn : (specialize p).eval (f t) ≠ 0 := fun hz ↦ hRoot ⟨p, p.property, hp, hz⟩
    exact eventuallySignEqOfNonroot (Or.inr hn)
  have hAll := (eventually_all.mpr hSign).filter_mono (nhdsWithin_le_nhds (s := Ioi (f t)))
  have hRight : ∀ᶠ u in 𝓝[>] (f t), f t < u := self_mem_nhdsWithin
  obtain ⟨u, hu, hsign⟩ := (hRight.and hAll).exists
  have hAt : Sum.elim (fun _ ↦ t) (fun _ ↦ f t) ∈ scalarGraphOn f s := ⟨ht, rfl⟩
  have hStable (p : MvPolynomial (Unit ⊕ Unit) ℝ) (hp : p ∈ Q) :
      sign (MvPolynomial.eval (Sum.elim (fun _ ↦ t) (fun _ ↦ f t)) p) =
        sign (MvPolynomial.eval (Sum.elim (fun _ ↦ t) (fun _ ↦ u)) p) := by
    simpa only [specialize, evalSpecializeScalar] using hsign ⟨p, hp⟩
  have hNew : Sum.elim (fun _ ↦ t) (fun _ ↦ u) ∈ scalarGraphOn f s := (hQ _ _ hStable).mp hAt
  exact hu.ne' hNew.2

/-- A unary semialgebraic graph on a right window
satisfies a single polynomial equation with nonzero scalar specialization on a smaller window. -/
lemma existsPolynomialEquationOnRightWindow {f : ℝ → ℝ} {η : ℝ} (hη : 0 < η)
    (hf : (scalarGraphOn f (Ioo 0 η)).isSemialgebraic) :
    ∃ p : MvPolynomial (Unit ⊕ Unit) ℝ, ∃ δ ∈ Ioc 0 η, ∀ t ∈ Ioo 0 δ,
      specializeScalar (fun _ ↦ t) p ≠ 0 ∧ (specializeScalar (fun _ ↦ t) p).eval (f t) = 0 := by
  classical
  obtain ⟨polys, hFinite, hStable⟩ := isSemialgebraic_iff_finite_sign_support.mp hf
  let Q := hFinite.toFinset
  have hQ (x y : _)
      (h : ∀ p ∈ Q, sign (MvPolynomial.eval x p) = sign (MvPolynomial.eval y p)) :
      x ∈ scalarGraphOn f (Ioo 0 η) ↔ y ∈ scalarGraphOn f (Ioo 0 η) :=
    hStable x y fun p hp ↦ h p (hFinite.mem_toFinset.mpr hp)
  let levels (p : MvPolynomial (Unit ⊕ Unit) ℝ) : Set (Unit → ℝ) :=
    (fun z : Unit ⊕ Unit → ℝ ↦ z ∘ Sum.inl) ''
      {z | z ∈ scalarGraphOn f (Ioo 0 η) ∧ z (Sum.inr ()) ∈ scalarRoots {p} (z ∘ Sum.inl)}
  have hLevel (p : ↥Q) : (levels p).isSemialgebraic :=
    isSemialgebraicBlockImage (isSemialgebraic_binary hf (isSemialgebraicScalarRoots {p.val}) And)
  have hCover (t : ℝ) (ht : t ∈ Ioo 0 η) : ∃ p : ↥Q, (fun _ ↦ t) ∈ levels p := by
    obtain ⟨p, hp, hn, he⟩ := memScalarRootsOfGraph hQ ht
    exact ⟨⟨p, hp⟩, Sum.elim (fun _ ↦ t) (fun _ ↦ f t),
      ⟨⟨ht, rfl⟩, p, Finset.mem_singleton_self _, hn, he⟩, rfl⟩
  -- Every piece of the finite cover is eventually either present or absent.
  have hConst (p : ↥Q) : ∃ b : Prop, ∀ᶠ t in 𝓝[>] (0 : ℝ), (fun _ ↦ t) ∈ levels p ↔ b := by
    obtain ⟨r, hr, hp | hp⟩ := Set.existsPositiveIntervalDecidingMembership (hLevel p)
    · exact ⟨True, Filter.Eventually.mono (Ioo_mem_nhdsGT hr) fun t ht ↦ iff_true_intro (hp t ht)⟩
    · exact ⟨False, Filter.Eventually.mono (Ioo_mem_nhdsGT hr) fun t ht ↦ iff_false_intro (hp t ht)⟩
  choose present hPresent using hConst
  have hAll := eventually_all.mpr hPresent
  have hWindow : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 η := Ioo_mem_nhdsGT hη
  obtain ⟨t, ht, hAt⟩ := (hWindow.and hAll).exists
  obtain ⟨p, hp⟩ := hCover t ht
  have hEventually := (hPresent p).mono fun _ h ↦ h.mpr ((hAt p).mp hp)
  obtain ⟨r, hr, hOn⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hEventually
  refine ⟨p, min r η, ⟨lt_min hr hη, min_le_right _ _⟩, fun u hu ↦ ?_⟩
  have hu' : u ∈ Ioo 0 r := ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩
  obtain ⟨z, ⟨hz, q, hq, hn, he⟩, hbase⟩ := hOn hu'
  have ht' : z (Sum.inl ()) = u := congrFun hbase ()
  have hv : z (Sum.inr ()) = f (z (Sum.inl ())) := hz.2
  have harg : z ∘ Sum.inl = fun _ ↦ u := hbase
  rw [Finset.mem_singleton.mp hq, harg] at hn he
  rw [hv, ht'] at he
  exact ⟨hn, he⟩

/-- Testing a semialgebraic predicate along a
semialgebraic scalar graph gives a semialgebraic set of input points. -/
private lemma isSemialgebraicAlongScalarGraph {f : ℝ → ℝ} {s : Set ℝ}
    (hf : (scalarGraphOn f s).isSemialgebraic) {T : Set (Unit ⊕ Unit → ℝ)}
    (hT : T.isSemialgebraic) :
    {x : Unit → ℝ | x () ∈ s ∧ Sum.elim x (fun _ ↦ f (x ())) ∈ T}.isSemialgebraic := by
  -- Restrict the graph by the predicate and eliminate the graph's output.
  convert isSemialgebraicBlockImage (isSemialgebraic_binary hf hT And) using 1
  ext x
  constructor
  · rintro ⟨hx, hp⟩
    exact ⟨Sum.elim x (fun _ ↦ f (x ())), ⟨⟨hx, rfl⟩, hp⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hp⟩, rfl⟩
    refine ⟨hz.1, ?_⟩
    have he : Sum.elim (z ∘ Sum.inl) (fun _ ↦ f (z (Sum.inl ()))) = z := by
      funext i
      cases i with
      | inl i => rfl
      | inr i =>
        cases i
        exact hz.2.symm
    exact Eq.mpr (congrArg (· ∈ T) he) hp

/-- The second coordinate is the distinguished polynomial variable. -/
@[expose] def scalarOptionEquiv : Unit ⊕ Unit ≃ Option Unit :=
  (Equiv.sumCongr (Equiv.refl Unit) (Equiv.equivPUnit Unit)).trans
    (Equiv.optionEquivSumPUnit.{0} Unit).symm

/-- Convert a polynomial in the scalar output with
polynomial coefficients in its input to the two-coordinate presentation. -/
@[expose] noncomputable def bivariateOfColumn (P : (MvPolynomial Unit ℝ)[X]) :
    MvPolynomial (Unit ⊕ Unit) ℝ :=
  MvPolynomial.rename scalarOptionEquiv.symm ((MvPolynomial.optionEquivLeft ℝ Unit).symm P)

/-- The column and bivariate presentations have the same evaluation. -/
lemma evalBivariateOfColumn (P : (MvPolynomial Unit ℝ)[X]) (t y : ℝ) :
    MvPolynomial.eval (Sum.elim (fun _ ↦ t) (fun _ ↦ y)) (bivariateOfColumn P) =
      (P.map (MvPolynomial.eval (fun _ ↦ t))).eval y := by
  -- Relabel the output slot as `none` and specialize the coefficient variables.
  have he : Sum.elim (fun _ ↦ t) (fun _ ↦ y) ∘ scalarOptionEquiv.symm =
      (fun o : Option Unit ↦ o.elim y (fun _ ↦ t)) := by
    funext i
    cases i with
    | none => rfl
    | some i => rfl
  rw [bivariateOfColumn, MvPolynomial.eval_rename, he, MvPolynomial.optionEquivLeft_elim_eval,
    AlgEquiv.apply_symm_apply]

/-- On a smaller right interval a semialgebraic scalar
graph has a polynomial equation whose output derivative is nowhere zero there. -/
private lemma existsRegularPolynomialEquationOnRightWindow {f : ℝ → ℝ} {η : ℝ} (hη : 0 < η)
    (hf : (scalarGraphOn f (Ioo 0 η)).isSemialgebraic) :
    ∃ P : (MvPolynomial Unit ℝ)[X], ∃ δ ∈ Ioc 0 η, ∀ t ∈ Ioo 0 δ,
      let specialized := P.map (MvPolynomial.eval (fun _ ↦ t))
      specialized.eval (f t) = 0 ∧ specialized.derivative.eval (f t) ≠ 0 := by
  classical
  let column := MvPolynomial.optionEquivLeft ℝ Unit
  let specialize (t : ℝ) (P : (MvPolynomial Unit ℝ)[X]) := P.map (MvPolynomial.eval (fun _ ↦ t))
  have hEval (P : (MvPolynomial Unit ℝ)[X]) (t y : ℝ) : (specialize t P).eval y =
      MvPolynomial.eval (Sum.elim (fun _ ↦ t) (fun _ ↦ y)) (bivariateOfColumn P) :=
    (evalBivariateOfColumn P t y).symm
  let equation (P : (MvPolynomial Unit ℝ)[X]) := ∃ δ ∈ Ioc 0 η, ∀ t ∈ Ioo 0 δ,
    specialize t P ≠ 0 ∧ (specialize t P).eval (f t) = 0
  have hExists : ∃ n : ℕ, ∃ P, P.natDegree = n ∧ equation P := by
    obtain ⟨p, δ, hδ, hp⟩ := existsPolynomialEquationOnRightWindow hη hf
    let P := column (MvPolynomial.rename scalarOptionEquiv p)
    have hpP : bivariateOfColumn P = p := by
      dsimp only [bivariateOfColumn, P, column]
      rw [AlgEquiv.symm_apply_apply, MvPolynomial.rename_rename,
        Equiv.symm_comp_self, MvPolynomial.rename_id, AlgHom.id_apply]
    have hSpecialize (t : ℝ) : specialize t P = specializeScalar (fun _ ↦ t) p := by
      refine Polynomial.funext fun y ↦ ?_
      rw [hEval, hpP, evalSpecializeScalar]
    refine ⟨P.natDegree, P, rfl, δ, hδ, fun t ht ↦ ?_⟩
    rw [hSpecialize]
    exact hp t ht
  -- Minimize symbolic output degree among equations valid on some right window.
  obtain ⟨P, hP, δ, hδ, hEq⟩ := Nat.find_spec hExists
  have hTest := isSemialgebraicAlongScalarGraph hf (isSemialgebraicEval_eq (bivariateOfColumn P.derivative) 0)
  obtain ⟨r, hr, hVanishing | hNonvanishing⟩ := Set.existsPositiveIntervalDecidingMembership hTest
  · exfalso
    have hWindow : 0 < min δ r := lt_min hδ.1 hr
    have hDegree (t : ℝ) (ht : t ∈ Ioo 0 δ) : (specialize t P).natDegree ≠ 0 := by
      intro hz
      obtain ⟨hn, he⟩ := hEq t ht
      have hC := Polynomial.eq_C_of_natDegree_eq_zero hz
      have hzero : (specialize t P).coeff 0 = 0 := by
        simpa only [Polynomial.eval_C] using (congrArg (Polynomial.eval (f t)) hC).symm.trans he
      exact hn (hC.trans (hzero ▸ map_zero Polynomial.C))
    have hPpos : P.natDegree ≠ 0 := by
      obtain ⟨t, ht⟩ := exists_between hδ.1
      exact fun hn ↦ hDegree t ht (Nat.eq_zero_of_le_zero (Polynomial.natDegree_map_le.trans_eq hn))
    have hDerivEq : equation P.derivative := by
      refine ⟨min δ r, ⟨hWindow, (min_le_left _ _).trans hδ.2⟩, fun t ht ↦ ?_⟩
      have htδ : t ∈ Ioo 0 δ := ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
      have hRoot := (hVanishing t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩).2
      refine ⟨?_, (hEval _ _ _).trans (hRoot.trans (map_zero _))⟩
      dsimp only [specialize]
      rw [← Polynomial.derivative_map]
      exact Polynomial.derivative_ne_zero.mpr (hDegree t htδ)
    exact (Polynomial.natDegree_derivative_lt hPpos).not_ge (hP ▸
      Nat.find_min' hExists ⟨P.derivative, rfl, hDerivEq⟩)
  · refine ⟨P, min δ r, ⟨lt_min hδ.1 hr, (min_le_left _ _).trans hδ.2⟩, fun t ht ↦ ?_⟩
    have htδ : t ∈ Ioo 0 δ := ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
    refine ⟨(hEq t htδ).2, fun hz ↦ hNonvanishing t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩ ?_⟩
    rw [Polynomial.derivative_map] at hz
    exact ⟨⟨ht.1, htδ.2.trans_le hδ.2⟩, (hEval _ _ _).symm.trans (hz.trans (map_zero _).symm)⟩

/-- Discontinuities of a semialgebraic scalar graph
are contained in countably many finite frontiers of rational cuts. -/
private lemma countableDiscontinuitiesOfScalarGraph {f : ℝ → ℝ} {s : Set ℝ}
    (hf : (scalarGraphOn f s).isSemialgebraic) : {t ∈ s | ¬ ContinuousWithinAt f s t}.Countable := by
  let lowerCut (a : ℚ) : Set ℝ := {t ∈ s | f t < a}
  let upperCut (a : ℚ) : Set ℝ := {t ∈ s | (a : ℝ) < f t}
  let ordinate : MvPolynomial (Unit ⊕ Unit) ℝ := MvPolynomial.X (Sum.inr ())
  have hLower (a : ℚ) : (frontier (lowerCut a)).Finite := by
    simpa only [lowerCut, preimage_ofPred_eq, mem_ofPred_eq, ordinate,
      MvPolynomial.eval_X, MvPolynomial.eval_C, Sum.elim_inr] using
      finiteFrontierOfSemialgebraic (isSemialgebraicAlongScalarGraph hf
        (isSemialgebraicEval_lt ordinate (MvPolynomial.C (a : ℝ))))
  have hUpper (a : ℚ) : (frontier (upperCut a)).Finite := by
    simpa only [upperCut, preimage_ofPred_eq, mem_ofPred_eq, ordinate,
      MvPolynomial.eval_X, MvPolynomial.eval_C, Sum.elim_inr] using
      finiteFrontierOfSemialgebraic (isSemialgebraicAlongScalarGraph hf
        (isSemialgebraicEval_lt (MvPolynomial.C (a : ℝ)) ordinate))
  -- Away from all these frontiers, rational cuts give arbitrarily small neighborhoods.
  refine ((countable_iUnion fun a ↦ (hLower a).countable).union
    (countable_iUnion fun a ↦ (hUpper a).countable)).mono ?_
  rintro t ⟨ht, hn⟩
  by_contra hFrontier
  refine hn (Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨a, ha, hat⟩ := exists_rat_btwn (sub_lt_self (f t) hε)
  obtain ⟨b, hbt, hb⟩ := exists_rat_btwn (lt_add_of_pos_right (f t) hε)
  have hA : t ∈ upperCut a := ⟨ht, hat⟩
  have hB : t ∈ lowerCut b := ⟨ht, hbt⟩
  have hInteriorA : t ∈ interior (upperCut a) := by
    by_contra ha'
    exact hFrontier (Or.inr (mem_iUnion.mpr ⟨a, (mem_frontier_iff_notMem_interior hA).mpr ha'⟩))
  have hInteriorB : t ∈ interior (lowerCut b) := by
    by_contra hb'
    exact hFrontier (Or.inl (mem_iUnion.mpr ⟨b, (mem_frontier_iff_notMem_interior hB).mpr hb'⟩))
  obtain ⟨δ, hδ, hBall⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (mem_interior_iff_mem_nhds.mp hInteriorA) (mem_interior_iff_mem_nhds.mp hInteriorB))
  refine ⟨δ, hδ, fun u _ hu ↦ ?_⟩
  have hu' := hBall (Metric.mem_ball.mpr hu)
  rw [Real.dist_eq, abs_lt]
  constructor
  · linarith only [ha, hu'.1.2]
  · linarith only [hb, hu'.2.2]

/-- The continuity test against all other graph points
is semialgebraic in the point at which the test is performed. -/
private lemma isSemialgebraicContinuityTest {G : Set (Unit ⊕ Unit → ℝ)} (hG : G.isSemialgebraic) :
    {z | ∀ ε > (0 : ℝ), ∃ r > (0 : ℝ), ∀ w ∈ G,
      (w (Sum.inl ()) - z (Sum.inl ())) ^ 2 < r ^ 2 →
        (w (Sum.inr ()) - z (Sum.inr ())) ^ 2 < ε ^ 2}.isSemialgebraic := by
  let α := Unit ⊕ Unit
  let ρ := (α ⊕ Unit) ⊕ Unit
  let test (z : α → ℝ) (ε r : ℝ) := ∀ w ∈ G,
    (w (Sum.inl ()) - z (Sum.inl ())) ^ 2 < r ^ 2 →
      (w (Sum.inr ()) - z (Sum.inr ())) ^ 2 < ε ^ 2
  let inside (i : α) : MvPolynomial (ρ ⊕ α) ℝ := MvPolynomial.X (Sum.inl (Sum.inl (Sum.inl i)))
  let outside (i : α) : MvPolynomial (ρ ⊕ α) ℝ := MvPolynomial.X (Sum.inr i)
  let ε : MvPolynomial (ρ ⊕ α) ℝ := MvPolynomial.X (Sum.inl (Sum.inl (Sum.inr ())))
  let r : MvPolynomial (ρ ⊕ α) ℝ := MvPolynomial.X (Sum.inl (Sum.inr ()))
  have hGraph := isSemialgebraic_preimage_polynomial hG outside
  have hSmall := isSemialgebraicEval_lt ((outside (Sum.inl ()) - inside (Sum.inl ())) ^ 2) (r ^ 2)
  have hBound := isSemialgebraicEval_lt ((outside (Sum.inr ()) - inside (Sum.inr ())) ^ 2) (ε ^ 2)
  have hInner : {z : ρ → ℝ | test ((z ∘ Sum.inl) ∘ Sum.inl) (z (Sum.inl (Sum.inr ()))) (z (Sum.inr ()))
      }.isSemialgebraic := by
    -- Quantify the comparison point of the graph first.
    simpa only [test, inside, outside, ε, r, mem_ofPred_eq, mem_preimage, map_pow, map_sub,
      MvPolynomial.eval_X, Function.comp_apply, Sum.elim_inl, Sum.elim_inr] using
      isSemialgebraic_forall_block (isSemialgebraic_binary hGraph
        (isSemialgebraic_binary hSmall hBound (· → ·)) (· → ·))
  have hr : {z : α ⊕ Unit → ℝ | ∃ r > (0 : ℝ), test (z ∘ Sum.inl) (z (Sum.inr ())) r
      }.isSemialgebraic := by
    refine isSemialgebraicExistsScalar ?_
    have hPos : {z : ρ → ℝ | 0 < z (Sum.inr ())}.isSemialgebraic := by
      simpa only [map_zero, MvPolynomial.eval_X] using
        isSemialgebraicEval_lt 0 (MvPolynomial.X (Sum.inr ()) : MvPolynomial ρ ℝ)
    exact isSemialgebraic_binary hPos hInner And
  -- Quantify the radius and tolerance in their original order.
  refine isSemialgebraicForallScalar ?_
  have hPos : {z : α ⊕ Unit → ℝ | 0 < z (Sum.inr ())}.isSemialgebraic := by
    simpa only [map_zero, MvPolynomial.eval_X] using
      isSemialgebraicEval_lt 0 (MvPolynomial.X (Sum.inr ()) : MvPolynomial (α ⊕ Unit) ℝ)
  exact isSemialgebraic_binary hPos hr (· → ·)

/-- The points where a semialgebraic scalar function
is discontinuous within its domain form a semialgebraic set. -/
private lemma isSemialgebraicDiscontinuityLocus {f : ℝ → ℝ} {s : Set ℝ}
    (hf : (scalarGraphOn f s).isSemialgebraic) :
    {x : Unit → ℝ | x () ∈ s ∧ ¬ ContinuousWithinAt f s (x ())}.isSemialgebraic := by
  -- Test a point against every other point of the graph, then project away its ordinate.
  convert isSemialgebraicAlongScalarGraph hf (isSemialgebraic_compl (isSemialgebraicContinuityTest hf)) using 1
  ext x
  refine and_congr_right fun _ ↦ not_congr ?_
  rw [Metric.continuousWithinAt_iff]
  have hSq (u v ε : ℝ) (hε : 0 < ε) : (u - v) ^ 2 < ε ^ 2 ↔ dist u v < ε := by
    rw [Real.dist_eq, ← sq_lt_sq₀ (abs_nonneg (u - v)) hε.le, sq_abs]
  constructor
  · intro h ε hε
    obtain ⟨r, hr, hbound⟩ := h ε hε
    refine ⟨r, hr, fun w hw hw' ↦ ?_⟩
    have hfy : w (Sum.inr ()) = f (w (Sum.inl ())) := hw.2
    rw [hfy]
    exact (hSq _ _ _ hε).mpr (hbound hw.1 ((hSq _ _ _ hr).mp hw'))
  · intro h ε hε
    obtain ⟨r, hr, hbound⟩ := h ε hε
    refine ⟨r, hr, fun u hu hu' ↦ ?_⟩
    let w : Unit ⊕ Unit → ℝ := Sum.elim (fun _ ↦ u) (fun _ ↦ f u)
    exact (hSq _ _ _ hε).mp (hbound w ⟨hu, rfl⟩ ((hSq _ _ _ hr).mpr hu'))

/-- A semialgebraic scalar graph is continuous on a
smaller right window, because the discontinuity locus cannot contain a window. -/
private lemma eventuallyContinuousOnOfSemialgebraicGraph {f : ℝ → ℝ} {η : ℝ} (hη : 0 < η)
    (hf : (scalarGraphOn f (Ioo 0 η)).isSemialgebraic) :
    ∃ δ ∈ Ioc 0 η, ContinuousOn f (Ioo 0 δ) := by
  classical
  obtain ⟨r, hr, hAll | hNone⟩ :=
    Set.existsPositiveIntervalDecidingMembership (isSemialgebraicDiscontinuityLocus hf)
  · -- The occupied-window alternative contradicts countability.
    have hc : (Ioo 0 r).Countable :=
      (countableDiscontinuitiesOfScalarGraph hf).mono (fun t ht ↦ hAll t ht)
    exact ((Cardinal.Real.Ioo_countable_iff.mp hc).not_gt hr).elim
  · refine ⟨min r η, ⟨lt_min hr hη, min_le_right _ _⟩, fun t ht ↦ ?_⟩
    have hsmall : Ioo 0 (min r η) ⊆ Ioo 0 η := fun _ hu ↦ ⟨hu.1, hu.2.trans_le (min_le_right _ _)⟩
    have hcon : ContinuousWithinAt f (Ioo 0 η) t := by
      by_contra hNot
      exact hNone t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩ ⟨hsmall ht, hNot⟩
    exact hcon.mono hsmall

/-- Differentiating a polynomial while varying one
coordinate evaluates its corresponding partial derivative. -/
private lemma hasDerivAtEvalUpdate {ι : Type*} [DecidableEq ι]
    (p : MvPolynomial ι ℝ) (valuation : ι → ℝ) (i : ι) :
    HasDerivAt (fun t ↦ MvPolynomial.eval (Function.update valuation i t) p)
      (MvPolynomial.eval valuation (MvPolynomial.pderiv i p)) (valuation i) := by
  -- Induct through constants, sums, and multiplication by a coordinate.
  induction p using MvPolynomial.induction_on with
  | C value =>
    simpa only [MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero] using
      hasDerivAt_const (valuation i) value
  | add p q hp hq =>
    have he : (fun t ↦ MvPolynomial.eval (Function.update valuation i t) (p + q)) =
        (fun t ↦ MvPolynomial.eval (Function.update valuation i t) p) +
          (fun t ↦ MvPolynomial.eval (Function.update valuation i t) q) :=
      funext fun _ ↦ map_add _ _ _
    rw [he, map_add, map_add]
    exact hp.add hq
  | mul_X p j hp =>
    have hVar : HasDerivAt (fun t ↦ Function.update valuation i t j)
        (MvPolynomial.eval valuation (MvPolynomial.pderiv i (MvPolynomial.X j))) (valuation i) := by
      by_cases heq : j = i
      · subst j
        have he : (fun t ↦ Function.update valuation i t i) = id :=
          funext fun t ↦ Function.update_self i t valuation
        rw [he, MvPolynomial.pderiv_X_self, map_one]
        exact hasDerivAt_id (valuation i)
      · simpa only [Function.update_of_ne heq, MvPolynomial.pderiv_X_of_ne heq, map_zero] using
          hasDerivAt_const (valuation i) (valuation j)
    have he : (fun t ↦ MvPolynomial.eval (Function.update valuation i t) (p * MvPolynomial.X j)) =
        (fun t ↦ MvPolynomial.eval (Function.update valuation i t) p) *
          (fun t ↦ Function.update valuation i t j) := by
      funext t
      rw [Pi.mul_apply, map_mul, MvPolynomial.eval_X]
    rw [he, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, MvPolynomial.eval_X]
    have h := hp.mul hVar
    rw [Function.update_eq_self] at h
    exact h

/-- Evaluating a polynomial at smooth coordinate
functions preserves continuous differentiability. -/
private lemma contDiffEvalPolynomial {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : MvPolynomial ι ℝ) {coordinates : E → ι → ℝ}
    (h : ∀ i, ContDiff ℝ 1 (fun x ↦ coordinates x i)) :
    ContDiff ℝ 1 (fun x ↦ MvPolynomial.eval (coordinates x) p) := by
  -- Each polynomial operation preserves differentiability of the evaluation.
  induction p using MvPolynomial.induction_on with
  | C value => simpa only [MvPolynomial.eval_C] using contDiff_const (c := value)
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul, MvPolynomial.eval_X] using hp.mul (h i)

/-- A real continuous linear map is scalar
multiplication by its value at one. -/
private lemma realContinuousLinearMap_apply (linear : ℝ →L[ℝ] ℝ) (t : ℝ) :
    linear t = t * linear 1 := by
  -- Write the input as its scalar multiple of one.
  calc
    linear t = linear (t • (1 : ℝ)) := by rw [smul_eq_mul, mul_one]
    _ = t * linear 1 := linear.map_smul t 1

/-- A real continuous linear map with nonzero value
at one is invertible. -/
private lemma realContinuousLinearMapInvertible (linear : ℝ →L[ℝ] ℝ) (h : linear 1 ≠ 0) :
    linear.IsInvertible := by
  -- The reciprocal scalar gives both inverse identities.
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := (linear 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_
  · refine ContinuousLinearMap.ext fun t ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [realContinuousLinearMap_apply linear ((linear 1)⁻¹ * t), mul_assoc, mul_comm t,
      ← mul_assoc, inv_mul_cancel₀ h, one_mul]
  · refine ContinuousLinearMap.ext fun t ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [realContinuousLinearMap_apply linear t, mul_comm t (linear 1), ← mul_assoc,
      inv_mul_cancel₀ h, one_mul]

/-- A continuous local solution of a smooth scalar
implicit equation is continuously differentiable at its regular point. -/
private lemma contDiffAtOfImplicitScalar {F : ℝ × ℝ → ℝ} {f : ℝ → ℝ} {t : ℝ}
    (hF : ContDiffAt ℝ 1 F (t, f t)) (hf : ContinuousAt f t)
    (hEquation : ∀ᶠ u in 𝓝 t, F (u, f u) = F (t, f t))
    (hnonzero : fderiv ℝ F (t, f t) (0, 1) ≠ 0) : ContDiffAt ℝ 1 f t := by
  -- Identify the continuous root branch with the local implicit function.
  have hinv : (fderiv ℝ F (t, f t) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible :=
    realContinuousLinearMapInvertible _ hnonzero
  have hone : (1 : WithTop ℕ∞) ≠ 0 := one_ne_zero
  have hLocal := hF.eventually_apply_eq_iff_implicitFunction hone hinv
  have hMap : Tendsto (fun u ↦ (u, f u)) (𝓝 t) (𝓝 (t, f t)) := continuousAt_id.prodMk hf
  have hEqual : hF.implicitFunction hone hinv =ᶠ[𝓝 t] f := by
    filter_upwards [hMap.eventually hLocal, hEquation] with u hu he
    exact hu.mp he
  exact (hF.contDiffAt_implicitFunction hone hinv).congr_of_eventuallyEq hEqual.symm

/-- View the two scalar coordinates of a pair as a valuation. -/
private def pairValuation (w : ℝ × ℝ) : Unit ⊕ Unit → ℝ :=
  Sum.elim (fun _ ↦ w.1) (fun _ ↦ w.2)

/-- Both coordinate functions of the real-plane
valuation are smooth. -/
private lemma contDiffPairValuation (i : Unit ⊕ Unit) :
    ContDiff ℝ 1 (fun w ↦ pairValuation w i) := by
  -- The two coordinates are the smooth product projections.
  cases i with
  | inl _ => exact contDiff_fst
  | inr _ => exact contDiff_snd

/-- The differential of a bivariate polynomial in the
two coordinate directions evaluates the corresponding partial derivatives. -/
private lemma fderivOfBivariatePolynomial (p : MvPolynomial (Unit ⊕ Unit) ℝ) (w : ℝ × ℝ) :
    let F := fun v : ℝ × ℝ ↦ MvPolynomial.eval (pairValuation v) p
    fderiv ℝ F w (1, 0) = MvPolynomial.eval (pairValuation w) (MvPolynomial.pderiv (Sum.inl ()) p) ∧
    fderiv ℝ F w (0, 1) = MvPolynomial.eval (pairValuation w) (MvPolynomial.pderiv (Sum.inr ()) p) := by
  let F := fun v : ℝ × ℝ ↦ MvPolynomial.eval (pairValuation v) p
  have hF : ContDiff ℝ 1 F := contDiffEvalPolynomial p contDiffPairValuation
  have hd := (hF.differentiable_one w).hasFDerivAt
  have hX (u : ℝ) : Function.update (pairValuation w) (Sum.inl ()) u = pairValuation (u, w.2) := by
    funext i
    rcases i with i | i
    · cases i
      exact Function.update_self _ _ _
    · exact Function.update_of_ne (Sum.inr_ne_inl) _ _
  have hY (u : ℝ) : Function.update (pairValuation w) (Sum.inr ()) u = pairValuation (w.1, u) := by
    funext i
    rcases i with i | i
    · exact Function.update_of_ne (Sum.inl_ne_inr) _ _
    · cases i
      exact Function.update_self _ _ _
  -- Compute each directional derivative in two ways and use uniqueness.
  have hdx := hd.comp_hasDerivAt_of_eq w.1
    ((hasDerivAt_id' w.1).prodMk (hasDerivAt_const w.1 w.2)) (Prod.eta w).symm
  have hdy := hd.comp_hasDerivAt_of_eq w.2
    ((hasDerivAt_const w.2 w.1).prodMk (hasDerivAt_id' w.2)) (Prod.eta w).symm
  constructor
  · apply hdx.unique
    have hx := hasDerivAtEvalUpdate p (pairValuation w) (Sum.inl ())
    simp only [hX] at hx
    exact hx
  · apply hdy.unique
    have hy := hasDerivAtEvalUpdate p (pairValuation w) (Sum.inr ())
    simp only [hY] at hy
    exact hy

/-- The vertical partial derivative of the bivariate
presentation agrees with the derivative of the specialized column. -/
private lemma evalBivariateVerticalPartial (P : (MvPolynomial Unit ℝ)[X]) (w : ℝ × ℝ) :
    MvPolynomial.eval (pairValuation w) (MvPolynomial.pderiv (Sum.inr ()) (bivariateOfColumn P)) =
      (P.map (MvPolynomial.eval (fun _ ↦ w.1))).derivative.eval w.2 := by
  -- Compare the derivative of the specialization with the vertical directional derivative.
  let F := fun v : ℝ × ℝ ↦ MvPolynomial.eval (pairValuation v) (bivariateOfColumn P)
  have hF : ContDiff ℝ 1 F := contDiffEvalPolynomial _ contDiffPairValuation
  have hCurve := (hF.differentiable_one w).hasFDerivAt.comp_hasDerivAt_of_eq w.2
    ((hasDerivAt_const w.2 w.1).prodMk (hasDerivAt_id' w.2)) (Prod.eta w).symm
  have he : F ∘ (fun u ↦ (w.1, u)) = fun u ↦ (P.map (MvPolynomial.eval (fun _ ↦ w.1))).eval u :=
    funext fun u ↦ evalBivariateOfColumn P w.1 u
  rw [he] at hCurve
  exact ((fderivOfBivariatePolynomial (bivariateOfColumn P) w).2.symm.trans
    (hCurve.unique ((P.map (MvPolynomial.eval (fun _ ↦ w.1))).hasDerivAt w.2)))

/-- On an open interval, a continuous regular root
branch of a polynomial is smooth and its slope satisfies the partial derivative equation. -/
private lemma contDiffAndSlopeOfRegularColumn {f : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hCont : ContinuousOn f s) (P : (MvPolynomial Unit ℝ)[X])
    (hEquation : ∀ t ∈ s, let p := P.map (MvPolynomial.eval (fun _ ↦ t))
      p.eval (f t) = 0 ∧ p.derivative.eval (f t) ≠ 0) :
    ContDiffOn ℝ 1 f s ∧ ∀ t ∈ s,
      let value := MvPolynomial.eval (pairValuation (t, f t))
      let p := bivariateOfColumn P
      value (MvPolynomial.pderiv (Sum.inl ()) p) + deriv f t * value (MvPolynomial.pderiv (Sum.inr ()) p) = 0 := by
  let p := bivariateOfColumn P
  let F := fun v : ℝ × ℝ ↦ MvPolynomial.eval (pairValuation v) p
  have hF : ContDiff ℝ 1 F := contDiffEvalPolynomial p contDiffPairValuation
  have hZero (t : ℝ) (ht : t ∈ s) : F (t, f t) = 0 :=
    (evalBivariateOfColumn P t (f t)).trans (hEquation t ht).1
  have hAt (t : ℝ) (ht : t ∈ s) : ContDiffAt ℝ 1 f t := by
    refine contDiffAtOfImplicitScalar (hF.contDiffAt) ((hCont t ht).continuousAt (hs.mem_nhds ht)) ?_ ?_
    · exact Filter.Eventually.mono (hs.mem_nhds ht) fun u hu ↦ (hZero u hu).trans (hZero t ht).symm
    · rw [(fderivOfBivariatePolynomial p (t, f t)).2, evalBivariateVerticalPartial]
      exact (hEquation t ht).2
  refine ⟨fun t ht ↦ (hAt t ht).contDiffWithinAt, fun t ht ↦ ?_⟩
  -- Differentiate the locally constant composite, then split its tangent vector.
  have hd := ((hF.differentiable_one (t, f t)).hasFDerivAt).comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk ((hAt t ht).differentiableAt one_ne_zero).hasDerivAt)
  have hConst : F ∘ (fun u ↦ (u, f u)) =ᶠ[𝓝 t] fun _ ↦ 0 :=
    Filter.Eventually.mono (hs.mem_nhds ht) fun u hu ↦ hZero u hu
  have hSlope := hd.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hConst)
  let L := fderiv ℝ F (t, f t)
  have hSum : ((1, deriv f t) : ℝ × ℝ) = (1, 0) + deriv f t • ((0, 1) : ℝ × ℝ) := by
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero]
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one, zero_add]
  change L (1, deriv f t) = 0 at hSlope
  have hx : L (1, 0) = MvPolynomial.eval (pairValuation (t, f t))
      (MvPolynomial.pderiv (Sum.inl ()) p) := (fderivOfBivariatePolynomial p (t, f t)).1
  have hy : L (0, 1) = MvPolynomial.eval (pairValuation (t, f t))
      (MvPolynomial.pderiv (Sum.inr ()) p) := (fderivOfBivariatePolynomial p (t, f t)).2
  rwa [hSum, map_add, map_smul, hx, hy, smul_eq_mul] at hSlope

/-- Restricting a scalar graph on a real interval to
a smaller open interval preserves semialgebraicity. -/
private lemma isSemialgebraicScalarGraphOnSubinterval {f : ℝ → ℝ} {s : Set ℝ} {l u : ℝ}
    (hf : (scalarGraphOn f s).isSemialgebraic) (hsub : Ioo l u ⊆ s) :
    (scalarGraphOn f (Ioo l u)).isSemialgebraic := by
  -- Intersect the graph with the two strict input-coordinate inequalities.
  let input : MvPolynomial (Unit ⊕ Unit) ℝ := MvPolynomial.X (Sum.inl ())
  have hInterval : {z : Unit ⊕ Unit → ℝ | z (Sum.inl ()) ∈ Ioo l u}.isSemialgebraic := by
    simpa only [mem_Ioo, mem_ofPred_eq, input, MvPolynomial.eval_C, MvPolynomial.eval_X] using
      isSemialgebraic_binary (isSemialgebraicEval_lt (MvPolynomial.C l) input)
        (isSemialgebraicEval_lt input (MvPolynomial.C u)) And
  convert isSemialgebraic_binary hInterval hf And using 1
  ext z
  exact ⟨fun hz ↦ ⟨hz.1, hsub hz.1, hz.2⟩, fun hz ↦ ⟨hz.1, hz.2.2⟩⟩

/-- An affine equation with a nonvanishing linear
coefficient defines a semialgebraic graph along a semialgebraic scalar graph. -/
private lemma isSemialgebraicAffineRootAlongScalarGraph {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : (scalarGraphOn f s).isSemialgebraic) (p q : MvPolynomial (Unit ⊕ Unit) ℝ)
    (hq : ∀ t ∈ s, MvPolynomial.eval (pairValuation (t, f t)) q ≠ 0)
    (hg : ∀ t ∈ s, MvPolynomial.eval (pairValuation (t, f t)) p +
      g t * MvPolynomial.eval (pairValuation (t, f t)) q = 0) :
    (scalarGraphOn g s).isSemialgebraic := by
  -- Use coordinates (input, root, original output) and project the original output away.
  let e : Unit ⊕ Unit → (Unit ⊕ Unit) ⊕ Unit := Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
  let inGraph : Set ((Unit ⊕ Unit) ⊕ Unit → ℝ) := (fun z ↦ z ∘ e) ⁻¹' scalarGraphOn f s
  have hGraph : inGraph.isSemialgebraic := by
    simpa only [inGraph, Function.comp_def, MvPolynomial.eval_X] using
      isSemialgebraic_preimage_polynomial hf (MvPolynomial.X ∘ e)
  let root : MvPolynomial ((Unit ⊕ Unit) ⊕ Unit) ℝ := MvPolynomial.X (Sum.inl (Sum.inr ()))
  have hProjected := isSemialgebraic_exists_block (isSemialgebraic_binary hGraph
    (isSemialgebraicEval_eq (MvPolynomial.rename e p + root * MvPolynomial.rename e q) 0) And)
  have hVal (z : Unit ⊕ Unit → ℝ) (y : Unit → ℝ) :
      Sum.elim z y ∘ e = pairValuation (z (Sum.inl ()), y ()) := by
    funext i
    rcases i with i | i <;> cases i <;> rfl
  convert hProjected using 1
  ext z
  simp only [mem_ofPred_eq, inGraph, mem_preimage, map_add, map_mul, map_zero, root,
    MvPolynomial.eval_X, MvPolynomial.eval_rename, hVal, Sum.elim_inl]
  constructor
  · intro hz
    rcases hz with ⟨ht, he⟩
    refine ⟨fun _ ↦ f (z (Sum.inl ())), ⟨ht, rfl⟩, ?_⟩
    change z (Sum.inr ()) = g (z (Sum.inl ())) at he
    rw [he]
    exact hg _ ht
  · rintro ⟨y, hy, hRoot⟩
    rcases hy with ⟨ht, hy⟩
    change z (Sum.inl ()) ∈ s at ht
    change y () = f (z (Sum.inl ())) at hy
    rw [hy] at hRoot
    exact ⟨ht, mul_right_cancel₀ (hq _ ht) (add_left_cancel (hRoot.trans (hg _ ht).symm))⟩

/-- A unary semialgebraic function is continuously
differentiable and monotone in one direction on a smaller right interval,
and its derivative has a semialgebraic graph there. -/
private lemma eventuallyContDiffOnOfSemialgebraicGraph {f : ℝ → ℝ} {η : ℝ} (hη : 0 < η)
    (hf : (scalarGraphOn f (Ioo 0 η)).isSemialgebraic) :
    ∃ δ ∈ Ioc 0 η, ContDiffOn ℝ 1 f (Ioo 0 δ) ∧
      (scalarGraphOn (deriv f) (Ioo 0 δ)).isSemialgebraic ∧
      (((∀ t ∈ Ioo 0 δ, 0 ≤ deriv f t) ∧ MonotoneOn f (Ioo 0 δ)) ∨
        ((∀ t ∈ Ioo 0 δ, deriv f t ≤ 0) ∧ AntitoneOn f (Ioo 0 δ))) := by
  -- Use the regular algebraic equation to control the derivative once continuity holds.
  obtain ⟨P, r, hr, hP⟩ := existsRegularPolynomialEquationOnRightWindow hη hf
  obtain ⟨s, hs, hContinuous⟩ := eventuallyContinuousOnOfSemialgebraicGraph hη hf
  let δ := min r s
  have hδ : δ ∈ Ioc 0 η := ⟨lt_min hr.1 hs.1, (min_le_left _ _).trans hr.2⟩
  have hCont : ContinuousOn f (Ioo 0 δ) :=
    hContinuous.mono fun _ ht ↦ ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
  have hEquation (t : ℝ) (ht : t ∈ Ioo 0 δ) := hP t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
  obtain ⟨hDiff, hSlope⟩ := contDiffAndSlopeOfRegularColumn isOpen_Ioo hCont P hEquation
  let p := bivariateOfColumn P
  have hGraph := isSemialgebraicScalarGraphOnSubinterval hf
    (l := 0) (u := δ) fun _ ht ↦ ⟨ht.1, ht.2.trans_le hδ.2⟩
  -- The vertical partial is nonzero, so the slope equation defines the derivative graph.
  have hDerivGraph := isSemialgebraicAffineRootAlongScalarGraph hGraph
    (MvPolynomial.pderiv (Sum.inl ()) p) (MvPolynomial.pderiv (Sum.inr ()) p)
    (fun t ht ↦ (evalBivariateVerticalPartial P (t, f t)).trans_ne (hEquation t ht).2) hSlope
  let output : MvPolynomial (Unit ⊕ Unit) ℝ := MvPolynomial.X (Sum.inr ())
  have hPositive : {z : Unit → ℝ | z () ∈ Ioo 0 δ ∧ 0 < deriv f (z ())}.isSemialgebraic := by
    simpa only [mem_ofPred_eq, map_zero, output, MvPolynomial.eval_X, Sum.elim_inr] using
      isSemialgebraicAlongScalarGraph hDerivGraph (isSemialgebraicEval_lt 0 output)
  obtain ⟨r', hr', hSign⟩ := existsPositiveIntervalDecidingMembership hPositive
  let ε := min δ r'
  have hεδ : Ioo 0 ε ⊆ Ioo 0 δ := fun _ ht ↦ ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
  have hεr : Ioo 0 ε ⊆ Ioo 0 r' := fun _ ht ↦ ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
  refine ⟨ε, ⟨lt_min hδ.1 hr', (min_le_left _ _).trans hδ.2⟩, hDiff.mono hεδ,
    isSemialgebraicScalarGraphOnSubinterval hDerivGraph hεδ, ?_⟩
  -- Eventual positivity yields monotonicity; eventual nonpositivity yields antitonicity.
  have hDifferentiable : DifferentiableOn ℝ f (interior (Ioo 0 ε)) :=
    (hDiff.differentiableOn one_ne_zero).mono (interior_subset.trans hεδ)
  rcases hSign with hPos | hNotPos
  · have hNonneg (t : ℝ) (ht : t ∈ Ioo 0 ε) : 0 ≤ deriv f t := by
      have h : 0 < deriv f t := (hPos t (hεr ht)).2
      exact h.le
    exact Or.inl ⟨hNonneg, monotoneOn_of_deriv_nonneg (convex_Ioo _ _) (hCont.mono hεδ)
      hDifferentiable (fun t ht ↦ hNonneg t (interior_subset ht))⟩
  · have hNonpos (t : ℝ) (ht : t ∈ Ioo 0 ε) : deriv f t ≤ 0 :=
      le_of_not_gt fun h ↦ hNotPos t (hεr ht) ⟨hεδ ht, h⟩
    exact Or.inr ⟨hNonpos, antitoneOn_of_deriv_nonpos (convex_Ioo _ _) (hCont.mono hεδ)
      hDifferentiable (fun t ht ↦ hNonpos t (interior_subset ht))⟩

/-- A semialgebraic relation with inhabited
right-window fibers has a section whose selected Euclidean coordinates are C¹
and have fixed-sign derivatives of monotone absolute value. -/
lemma existsRegularSection {κ : Type*} [Finite κ] {d : ℕ}
    {S : Set (Unit ⊕ κ → ℝ)} (hS : S.isSemialgebraic) (coordinate : Fin d → κ)
    {η : ℝ} (hη : 0 < η) (hFiber : ∀ t ∈ Ioo 0 η,
      ∃ w : κ → ℝ, Sum.elim (fun _ ↦ t) w ∈ S) :
    ∃ δ ∈ Ioc 0 η, ∃ f : ℝ → κ → ℝ,
      (∀ t ∈ Ioo 0 δ, Sum.elim (fun _ ↦ t) (f t) ∈ S) ∧
      ContDiffOn ℝ 1 (fun t ↦ (WithLp.toLp 2 (f t ∘ coordinate) : EuclideanSpace ℝ (Fin d)))
        (Ioo 0 δ) ∧
      (∀ i : Fin d, (∀ t ∈ Ioo 0 δ, 0 ≤ deriv (fun s ↦ f s (coordinate i)) t) ∨
        (∀ t ∈ Ioo 0 δ, deriv (fun s ↦ f s (coordinate i)) t ≤ 0)) ∧
      (∀ i : Fin d, MonotoneOn (fun t ↦ |deriv (fun s ↦ f s (coordinate i)) t|) (Ioo 0 δ) ∨
        AntitoneOn (fun t ↦ |deriv (fun s ↦ f s (coordinate i)) t|) (Ioo 0 δ)) := by
  classical
  -- Choose the whole tuple jointly and project its scalar coordinates.
  obtain ⟨T, hsub, hT, hunique⟩ := existsSemialgebraicSection hS
  have hPick (t : ℝ) (ht : t ∈ Ioo 0 η) := hunique (fun _ ↦ t) (hFiber t ht)
  let f (t : ℝ) (i : κ) := if ht : t ∈ Ioo 0 η then (hPick t ht).choose i else 0
  have hf (t : ℝ) (ht : t ∈ Ioo 0 η) : Sum.elim (fun _ ↦ t) (f t) ∈ T := by
    simpa only [f, dite_eq_left ht] using (hPick t ht).choose_spec.1
  have hu (t : ℝ) (ht : t ∈ Ioo 0 η) (w : κ → ℝ) (hw : Sum.elim (fun _ ↦ t) w ∈ T) :
      w = f t := by
    simpa only [f, dite_eq_left ht] using (hPick t ht).choose_spec.2 w hw
  have hGraph (i : Fin d) : (scalarGraphOn (fun t ↦ f t (coordinate i)) (Ioo 0 η)).isSemialgebraic := by
    simpa only [MvPolynomial.eval_X] using
      isSemialgebraicSectionPolynomial hT f 0 η hf hu (MvPolynomial.X (coordinate i))
  choose ε hε hSmooth hDerivative hSign using fun i ↦
    eventuallyContDiffOnOfSemialgebraicGraph hη (hGraph i)
  choose r hr _ _ hMono using fun i ↦
    eventuallyContDiffOnOfSemialgebraicGraph (hε i).1 (hDerivative i)
  -- Intersect the finitely many right windows, including the empty coordinate family.
  have hWindows : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i : Fin d, t ∈ Ioo 0 (r i) :=
    eventually_all.mpr fun i ↦ Ioo_mem_nhdsGT (hr i).1
  obtain ⟨q, hq, hCommon⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hWindows
  let δ := min η q
  have hδ : δ ∈ Ioc 0 η := ⟨lt_min hη hq, min_le_left _ _⟩
  have hsubr (i : Fin d) : Ioo 0 δ ⊆ Ioo 0 (r i) :=
    fun _ ht ↦ hCommon ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩ i
  have hsubε (i : Fin d) : Ioo 0 δ ⊆ Ioo 0 (ε i) :=
    fun _ ht ↦ ⟨ht.1, (hsubr i ht).2.trans_le (hr i).2⟩
  refine ⟨δ, hδ, f, fun t ht ↦ hsub (hf t ⟨ht.1, ht.2.trans_le hδ.2⟩),
    (contDiffOn_piLp 2).mpr fun i ↦ (hSmooth i).mono (hsubε i), ?_, ?_⟩
  · intro i
    exact (hSign i).imp (fun h t ht ↦ h.1 t (hsubε i ht)) (fun h t ht ↦ h.1 t (hsubε i ht))
  · -- On each fixed-sign window, taking the absolute value either preserves or reverses order.
    intro i
    rcases hSign i with hPos | hNeg
    · have he : EqOn (fun t ↦ |deriv (fun s ↦ f s (coordinate i)) t|)
          (deriv (fun s ↦ f s (coordinate i))) (Ioo 0 δ) :=
        fun t ht ↦ abs_of_nonneg (hPos.1 t (hsubε i ht))
      exact (hMono i).imp (fun h ↦ (h.2.mono (hsubr i)).congr he.symm)
        (fun h ↦ (h.2.mono (hsubr i)).congr he.symm)
    · rcases hMono i with hIncreasing | hDecreasing
      · refine Or.inr fun a ha b hb hab ↦ ?_
        simpa only [abs_of_nonpos (hNeg.1 a (hsubε i ha)), abs_of_nonpos (hNeg.1 b (hsubε i hb))]
          using neg_le_neg (hIncreasing.2 (hsubr i ha) (hsubr i hb) hab)
      · refine Or.inl fun a ha b hb hab ↦ ?_
        simpa only [abs_of_nonpos (hNeg.1 a (hsubε i ha)), abs_of_nonpos (hNeg.1 b (hsubε i hb))]
          using neg_le_neg (hDecreasing.2 (hsubr i ha) (hsubr i hb) hab)

end Set

namespace Set

/-- A unary semialgebraic function is continuously
differentiable and monotone in one direction on a smaller right interval,
and its derivative has a semialgebraic graph there. -/
lemma exists_contDiffOn_monotone_or_antitone {f : ℝ → ℝ} {η : ℝ} (hη : 0 < η)
    (hf : (scalarGraphOn f (Ioo 0 η)).isSemialgebraic) :
    ∃ δ ∈ Ioc 0 η, ContDiffOn ℝ 1 f (Ioo 0 δ) ∧
      (scalarGraphOn (deriv f) (Ioo 0 δ)).isSemialgebraic ∧
      (MonotoneOn f (Ioo 0 δ) ∨ AntitoneOn f (Ioo 0 δ)) := by
  obtain ⟨δ, hδ, hC, hgraph, hm⟩ := eventuallyContDiffOnOfSemialgebraicGraph hη hf
  exact ⟨δ, hδ, hC, hgraph, hm.imp And.right And.right⟩

end Set
