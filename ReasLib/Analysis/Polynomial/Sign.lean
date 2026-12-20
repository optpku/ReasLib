/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Order.IntermediateValue
public import ReasLib.Order.CutProfile
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-! Sign realization in real polynomial gaps and eventual signs at infinity. -/

public section

namespace Set

/-- Open real gaps, including unbounded ones,
are preconnected. -/
lemma isPreconnected_realGap (lower upper : Option ℝ) : IsPreconnected (realGap lower upper) := by
  -- These four endpoint configurations exhaust the standard real intervals.
  rcases lower with _ | lower <;> rcases upper with _ | upper
  · simpa only [realGap, Option.elim_none, and_true, ofPred_true] using
      (isPreconnected_univ (α := ℝ))
  · simpa only [realGap, Set.Iio, Option.elim_none, Option.elim_some, true_and] using
      (isPreconnected_Iio (a := upper))
  · simpa only [realGap, Set.Ioi, Option.elim_none, Option.elim_some, and_true] using
      (isPreconnected_Ioi (a := lower))
  · exact isPreconnected_Ioo

end Set

namespace Polynomial

open Set (realGap)
open SignType (sign)

/-- Strictly increasing open intervals realize
the negative, zero, and positive signs according to their two endpoint tests. -/
private lemma exists_sign_mem_Ioo_iff {a b : ℝ} (hab : a < b) (s : SignType) :
    (∃ z ∈ Set.Ioo a b, sign z = s) ↔
      (s = -1 ∧ a < 0) ∨ (s = 0 ∧ a < 0 ∧ 0 < b) ∨ (s = 1 ∧ 0 < b) := by
  -- A witness's sign locates it relative to zero; density gives the converse.
  have hzn : (0 : SignType) ≠ -1 := by decide
  have hzp : (0 : SignType) ≠ 1 := by decide
  have hnp : (-1 : SignType) ≠ 1 := by decide
  rcases SignType.trichotomy s with rfl | rfl | rfl <;>
    simp only [hzn, hzn.symm, hzp, hzp.symm, hnp, hnp.symm, true_and, false_and, false_or, or_false,
      sign_eq_neg_one_iff, sign_eq_zero_iff, sign_eq_one_iff]
  all_goals first
  | exact ⟨fun ⟨z, hz, hn⟩ ↦ hz.1.trans hn, fun ha ↦
      let ⟨z, haz, hzb⟩ := exists_between (lt_min hab ha)
      ⟨z, ⟨haz, hzb.trans_le (min_le_left _ _)⟩, hzb.trans_le (min_le_right _ _)⟩⟩
  | exact ⟨fun ⟨z, hz, hp⟩ ↦ hp.trans hz.2, fun hb ↦
      let ⟨z, haz, hzb⟩ := exists_between (max_lt hab hb)
      ⟨z, ⟨(le_max_left _ _).trans_lt haz, hzb⟩, (le_max_right _ _).trans_lt haz⟩⟩
  | exact ⟨fun ⟨_, hz, heq⟩ ↦ heq ▸ hz, fun hz ↦ ⟨0, hz, rfl⟩⟩

/-- Open intervals with the same signs at
corresponding endpoints realize the same signs. -/
private lemma exists_sign_mem_Ioo_congr {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (ha : sign a = sign c) (hb : sign b = sign d) (s : SignType) :
    (∃ z ∈ Set.Ioo a b, sign z = s) ↔ ∃ z ∈ Set.Ioo c d, sign z = s := by
  -- Rewrite the endpoint tests into equalities of signs.
  simp only [exists_sign_mem_Ioo_iff hab, exists_sign_mem_Ioo_iff hcd,
    ← sign_eq_neg_one_iff, ← sign_eq_one_iff, ha, hb]

/-- Equal nonzero derivative signs throughout
two bounded monotonicity gaps and equal endpoint signs give identical realized signs. -/
lemma exists_eval_sign_Ioo_congr {p q : ℝ[X]} {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) (ha : sign (p.eval a) = sign (q.eval c))
    (hb : sign (p.eval b) = sign (q.eval d)) {orientation : SignType} (hne : orientation ≠ 0)
    (hp : ∀ x ∈ Set.Ioo a b, sign (p.derivative.eval x) = orientation)
    (hq : ∀ y ∈ Set.Ioo c d, sign (q.derivative.eval y) = orientation) (s : SignType) :
    (∃ x ∈ Set.Ioo a b, sign (p.eval x) = s) ↔ ∃ y ∈ Set.Ioo c d, sign (q.eval y) = s := by
  -- Compare signs in the images of the gaps, using strict monotonicity and the IVT.
  have hImage (f : ℝ → ℝ) (u v : ℝ) :
      (∃ z ∈ f '' Set.Ioo u v, sign z = s) ↔ ∃ x ∈ Set.Ioo u v, sign (f x) = s := by
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, hsign⟩
      exact ⟨x, hx, hsign⟩
    · rintro ⟨x, hx, hsign⟩
      exact ⟨f x, ⟨x, hx, rfl⟩, hsign⟩
  have hIncreasing {r : ℝ[X]} {u v : ℝ}
      (h : ∀ x ∈ Set.Ioo u v, sign (r.derivative.eval x) = 1) :
      StrictMonoOn r.eval (Set.Icc u v) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) r.continuousOn ?_
    rw [interior_Icc]
    intro x hx
    rw [r.deriv]
    exact sign_eq_one_iff.mp (h x hx)
  have hDecreasing {r : ℝ[X]} {u v : ℝ}
      (h : ∀ x ∈ Set.Ioo u v, sign (r.derivative.eval x) = -1) :
      StrictAntiOn r.eval (Set.Icc u v) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) r.continuousOn ?_
    rw [interior_Icc]
    intro x hx
    rw [r.deriv]
    exact sign_eq_neg_one_iff.mp (h x hx)
  have habL : a ∈ Set.Icc a b := ⟨le_rfl, hab.le⟩
  have habR : b ∈ Set.Icc a b := ⟨hab.le, le_rfl⟩
  have hcdL : c ∈ Set.Icc c d := ⟨le_rfl, hcd.le⟩
  have hcdR : d ∈ Set.Icc c d := ⟨hcd.le, le_rfl⟩
  rw [← hImage, ← hImage]
  rcases SignType.trichotomy orientation with rfl | rfl | rfl
  · have hpm := hDecreasing hp
    have hqm := hDecreasing hq
    rw [p.continuousOn.image_Ioo_of_strictAntiOn hab.le hpm,
      q.continuousOn.image_Ioo_of_strictAntiOn hcd.le hqm]
    exact exists_sign_mem_Ioo_congr (hpm habL habR hab) (hqm hcdL hcdR hcd) hb ha s
  · exact (hne rfl).elim
  · have hpm := hIncreasing hp
    have hqm := hIncreasing hq
    rw [p.continuousOn.image_Ioo_of_strictMonoOn hab.le hpm,
      q.continuousOn.image_Ioo_of_strictMonoOn hcd.le hqm]
    exact exists_sign_mem_Ioo_congr (hpm habL habR hab) (hqm hcdL hcdR hcd) ha hb s

/-- A finite boundary uses the sign at the
endpoint, while an absent boundary uses the eventual sign along the tail. -/
@[expose] def HasBoundarySign (p : ℝ[X]) (tail : Filter ℝ) (endpoint : Option ℝ) (s : SignType) : Prop :=
  endpoint.elim (∀ᶠ x in tail, sign (p.eval x) = s) (fun x ↦ sign (p.eval x) = s)

/-- At a finite endpoint, the boundary sign is the sign of the polynomial there. -/
theorem hasBoundarySign_some {p : ℝ[X]} {tail : Filter ℝ} {x : ℝ} {s : SignType} :
    HasBoundarySign p tail (some x) s ↔ sign (p.eval x) = s :=
  Iff.rfl

/-- At an absent endpoint, the boundary sign is the eventual sign along the given filter. -/
theorem hasBoundarySign_none {p : ℝ[X]} {tail : Filter ℝ} {s : SignType} :
    HasBoundarySign p tail none s ↔ ∀ᶠ x in tail, sign (p.eval x) = s :=
  Iff.rfl

/-- Truncate an open gap around a prescribed
point while retaining the signs at both boundaries. -/
private lemma exists_truncation_realGap {p : ℝ[X]} {l u : Option ℝ} {x : ℝ}
    (hx : x ∈ realGap l u) {lo hi : SignType}
    (hl : HasBoundarySign p Filter.atBot l lo) (hu : HasBoundarySign p Filter.atTop u hi) :
    ∃ a b : ℝ, x ∈ Set.Ioo a b ∧ Set.Ioo a b ⊆ realGap l u ∧
      sign (p.eval a) = lo ∧ sign (p.eval b) = hi := by
  -- Keep a finite endpoint; at infinity take a sample strictly beyond the anchor.
  have hleft : ∃ a : ℝ, a < x ∧ sign (p.eval a) = lo ∧
      ∀ z : ℝ, a < z → l.elim True (· < z) := by
    rcases l with _ | a
    · obtain ⟨a, ha, hsign⟩ := ((Filter.eventually_lt_atBot x).and hl).exists
      exact ⟨a, ha, hsign, fun _ _ ↦ trivial⟩
    · exact ⟨a, hx.1, hl, fun _ hz ↦ hz⟩
  have hright : ∃ b : ℝ, x < b ∧ sign (p.eval b) = hi ∧
      ∀ z : ℝ, z < b → u.elim True (z < ·) := by
    rcases u with _ | b
    · obtain ⟨b, hb, hsign⟩ := ((Filter.eventually_gt_atTop x).and hu).exists
      exact ⟨b, hb, hsign, fun _ _ ↦ trivial⟩
    · exact ⟨b, hx.2, hu, fun _ hz ↦ hz⟩
  obtain ⟨a, ha, hal, ha'⟩ := hleft
  obtain ⟨b, hb, hbu, hb'⟩ := hright
  exact ⟨a, b, ⟨ha, hb⟩, fun _ hz ↦ ⟨ha' _ hz.1, hb' _ hz.2⟩, hal, hbu⟩

/-- In two nonempty open gaps, matching
boundary signs and matching nonzero derivative signs give equal sign ranges. -/
lemma exists_eval_sign_realGap_congr {p q : ℝ[X]} {l u l' u' : Option ℝ}
    (hL : (realGap l u).Nonempty) (hR : (realGap l' u').Nonempty)
    {lo hi : SignType} (hpl : HasBoundarySign p Filter.atBot l lo)
    (hpu : HasBoundarySign p Filter.atTop u hi) (hql : HasBoundarySign q Filter.atBot l' lo)
    (hqu : HasBoundarySign q Filter.atTop u' hi)
    {orientation : SignType} (hne : orientation ≠ 0)
    (hp : ∀ x ∈ realGap l u, sign (p.derivative.eval x) = orientation)
    (hq : ∀ y ∈ realGap l' u', sign (q.derivative.eval y) = orientation) (s : SignType) :
    (∃ x ∈ realGap l u, sign (p.eval x) = s) ↔ ∃ y ∈ realGap l' u', sign (q.eval y) = s := by
  -- Truncate around the witness and any anchor in the other gap, then use the bounded case.
  have transfer {f g : ℝ[X]} {a b c d : Option ℝ}
      (hG : (realGap c d).Nonempty) (hfa : HasBoundarySign f Filter.atBot a lo)
      (hfb : HasBoundarySign f Filter.atTop b hi) (hgc : HasBoundarySign g Filter.atBot c lo)
      (hgd : HasBoundarySign g Filter.atTop d hi)
      (hf : ∀ x ∈ realGap a b, sign (f.derivative.eval x) = orientation)
      (hg : ∀ x ∈ realGap c d, sign (g.derivative.eval x) = orientation)
      (hex : ∃ x ∈ realGap a b, sign (f.eval x) = s) :
      ∃ y ∈ realGap c d, sign (g.eval y) = s := by
    obtain ⟨x, hx, hxs⟩ := hex
    obtain ⟨z, hz⟩ := hG
    obtain ⟨a₀, b₀, hxab, hab, hal, hbu⟩ := exists_truncation_realGap hx hfa hfb
    obtain ⟨c₀, d₀, hzcd, hcd, hcl, hdu⟩ := exists_truncation_realGap hz hgc hgd
    obtain ⟨y, hy, hys⟩ := (exists_eval_sign_Ioo_congr (hxab.1.trans hxab.2)
      (hzcd.1.trans hzcd.2) (hal.trans hcl.symm) (hbu.trans hdu.symm) hne
      (fun _ ht ↦ hf _ (hab ht)) (fun _ ht ↦ hg _ (hcd ht)) s).mp ⟨x, hxab, hxs⟩
    exact ⟨y, hcd hy, hys⟩
  exact ⟨transfer hR hpl hpu hql hqu hp hq, transfer hL hql hqu hpl hpu hq hp⟩

/-- At positive infinity, a nonconstant
real polynomial has the sign of its leading coefficient. -/
lemma eventually_sign_eval_atTop {p : ℝ[X]} (hdeg : 0 < p.natDegree) :
    ∀ᶠ x in Filter.atTop, sign (p.eval x) = sign p.leadingCoeff := by
  -- Both tail limits are ordered by the sign of the nonzero leading coefficient.
  have hne : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hdeg)
  have hdegree := natDegree_pos_iff_degree_pos.mp hdeg
  rcases hne.lt_or_gt with hneg | hpos
  · rw [sign_neg hneg]
    exact ((p.tendsto_atBot_of_leadingCoeff_nonpos hdegree hneg.le).eventually_lt_atBot 0).mono
      fun _ hx ↦ sign_neg hx
  · rw [sign_pos hpos]
    exact ((p.tendsto_atTop_of_leadingCoeff_nonneg hdegree hpos.le).eventually_gt_atTop 0).mono
      fun _ hx ↦ sign_pos hx

/-- At negative infinity, the leading sign
is multiplied by the degree-parity factor `(-1) ^ p.natDegree`. -/
lemma eventually_sign_eval_atBot {p : ℝ[X]} (hdeg : 0 < p.natDegree) :
    ∀ᶠ x in Filter.atBot, sign (p.eval x) = sign (p.leadingCoeff * (-1) ^ p.natDegree) := by
  -- Reflect the variable and read the positive-tail sign of the reflected polynomial.
  have hnegX : (-X : ℝ[X]).natDegree ≠ 0 := by
    rw [natDegree_neg, natDegree_X]
    exact Nat.one_ne_zero
  have hcomp : 0 < (p.comp (-X)).natDegree := by
    simpa only [natDegree_comp, natDegree_neg, natDegree_X, mul_one] using hdeg
  have htail := Filter.tendsto_neg_atBot_atTop.eventually (eventually_sign_eval_atTop hcomp)
  simpa only [Function.comp_apply, eval_comp, eval_neg, eval_X, neg_neg, leadingCoeff_comp hnegX,
    leadingCoeff_neg, leadingCoeff_X] using htail

/-- For nonconstant polynomials of the same
degree, the leading coefficient sign determines both common tail signs. -/
lemma exists_pairedTailSigns {p q : ℝ[X]} (hp : 0 < p.natDegree)
    (hdeg : p.natDegree = q.natDegree) (hsg : sign p.leadingCoeff = sign q.leadingCoeff) :
    (∃ s, HasBoundarySign p Filter.atBot none s ∧ HasBoundarySign q Filter.atBot none s) ∧
    (∃ s, HasBoundarySign p Filter.atTop none s ∧ HasBoundarySign q Filter.atTop none s) := by
  -- At the negative tail the degree factors agree, and at the positive tail neither is needed.
  have hq : 0 < q.natDegree := hdeg ▸ hp
  have hbot : sign (p.leadingCoeff * (-1) ^ p.natDegree) =
      sign (q.leadingCoeff * (-1) ^ q.natDegree) := by
    rw [sign_mul, sign_mul, hdeg, hsg]
  exact ⟨⟨_, eventually_sign_eval_atBot hp, hbot.symm ▸ eventually_sign_eval_atBot hq⟩,
    ⟨_, eventually_sign_eval_atTop hp, hsg.symm ▸ eventually_sign_eval_atTop hq⟩⟩

end Polynomial
