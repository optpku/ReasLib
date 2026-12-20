/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.BoundedVariation
public import ReasLib.MeasureTheory.Integral.FundamentalTheorem
public import ReasLib.Topology.EMetricSpace.Variation
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Primitives with derivatives of bounded variation

Both the primitive identity and bounded variation glue across common
endpoints. The representative of the derivative may take any value at
a division point, so the pieces need only agree on the primitive.
-/

public section

open Set MeasureTheory intervalIntegral
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f d : ℝ → E} {s t : Set ℝ} {a b c : ℝ}

/-- A primitive, together with a bounded variation representative of its derivative. -/
structure IsBVPrimitiveOn (f d : ℝ → E) (s : Set ℝ) : Prop where
  variation : BoundedVariationOn d s
  integral_of_le : ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → x ≤ y → ∫ u in x..y, d u = f y - f x

namespace IsBVPrimitiveOn

theorem sub_eq_integral (h : IsBVPrimitiveOn f d s) (ha : a ∈ s) (hb : b ∈ s) :
    f b - f a = ∫ u in a..b, d u := by
  rcases le_total a b with hab | hba
  · exact (h.integral_of_le ha hb hab).symm
  · rw [integral_symm, h.integral_of_le hb ha hba, neg_sub]

theorem union (h : IsBVPrimitiveOn f d s) (k : IsBVPrimitiveOn f d t)
    (hs : OrdConnected s) (ht : OrdConnected t) (ha : IsGreatest s a) (ha' : IsLeast t a) :
    IsBVPrimitiveOn f d (s ∪ t) := by
  refine ⟨h.variation.union k.variation ha ha', ?_⟩
  rintro x (hx | hx) y (hy | hy) hxy
  · exact h.integral_of_le hx hy hxy
  · have hi : IntervalIntegrable d volume x a :=
      h.variation.intervalIntegrable (by rw [uIcc_of_le (ha.2 hx)]; exact hs.out hx ha.1)
    have hj : IntervalIntegrable d volume a y :=
      k.variation.intervalIntegrable (by rw [uIcc_of_le (ha'.2 hy)]; exact ht.out ha'.1 hy)
    rw [← integral_add_adjacent_intervals hi hj, ← h.sub_eq_integral hx ha.1,
      ← k.sub_eq_integral ha'.1 hy, sub_add_sub_cancel']
  · have : x = y := hxy.antisymm ((ha.2 hy).trans (ha'.2 hx))
    simp [this]
  · exact k.integral_of_le hx hy hxy

theorem append (h : IsBVPrimitiveOn f d (Icc a b)) (k : IsBVPrimitiveOn f d (Icc b c))
    (hab : a ≤ b) (hbc : b ≤ c) : IsBVPrimitiveOn f d (Icc a c) := by
  rw [← Icc_union_Icc_eq_Icc hab hbc]
  exact h.union k ordConnected_Icc ordConnected_Icc (isGreatest_Icc hab) (isLeast_Icc hbc)

/-- On constant pieces, the values of the derivative on the boundary do not matter. -/
theorem of_const {z : E} (h : EqOn f (fun _ ↦ z) s) (hs : OrdConnected s)
    (hb : (s \ interior s).Finite) : IsBVPrimitiveOn f (deriv f) s := by
  have hd : EqOn (deriv f) (fun _ ↦ 0) (interior s) := by
    simpa using (h.mono interior_subset).deriv isOpen_interior
  have hv : BoundedVariationOn (fun _ : ℝ ↦ (0 : E)) s := by
    rw [BoundedVariationOn, eVariationOn.constant_on]
    · exact ENNReal.zero_ne_top
    exact (subsingleton_singleton (a := (0 : E))).anti (by simp)
  refine ⟨hv.congr_of_finite hb fun x hx ↦
    (hd (by_contra fun hh ↦ hx.2 ⟨hx.1, hh⟩)).symm, ?_⟩
  intro x hx y hy hxy
  rw [integral_congr_Ioo_of_le hxy
    (hd.mono (interior_maximal (Ioo_subset_Icc_self.trans (hs.out hx hy)) isOpen_Ioo)),
    h hy, h hx]
  simp

theorem extend_by_zero (h : IsBVPrimitiveOn f (deriv f) (Icc a b)) (hab : a ≤ b)
    (hz : ∀ x ∉ Ioo a b, f x = 0) : IsBVPrimitiveOn f (deriv f) univ := by
  have hl : IsBVPrimitiveOn f (deriv f) (Iic a) :=
    of_const (z := 0) (fun x hx ↦ hz x fun hx' ↦ (not_lt.mpr hx) hx'.1)
      ordConnected_Iic (by simp)
  have hr : IsBVPrimitiveOn f (deriv f) (Ici b) :=
    of_const (z := 0) (fun x hx ↦ hz x fun hx' ↦ (not_lt.mpr hx) hx'.2)
      ordConnected_Ici (by simp)
  have hm := h.union hr ordConnected_Icc ordConnected_Ici (isGreatest_Icc hab) isLeast_Ici
  rw [Icc_union_Ici_eq_Ici hab] at hm
  rw [← Iic_union_Ici (a := a)]
  exact hl.union hm ordConnected_Iic ordConnected_Ici isGreatest_Iic isLeast_Ici

end IsBVPrimitiveOn

/-- A C² piece admits any representative of its derivative agreeing on the interior. -/
theorem ContDiffOn.isBVPrimitiveOn [CompleteSpace E] {n : ℕ∞ω}
    (h : ContDiffOn ℝ n f (Icc a b)) (hn : 2 ≤ n) (hd : EqOn d (deriv f) (Ioo a b)) :
    IsBVPrimitiveOn f d (Icc a b) := by
  refine ⟨?_, fun x hx y hy hxy ↦ (h.mono (Icc_subset_Icc hx.1 hy.2)).integral_eq_sub_of_eqOn_deriv
    (le_trans (by norm_num : (1 : ℕ∞ω) ≤ 2) hn) hxy (hd.mono (Ioo_subset_Ioo hx.1 hy.2))⟩
  rcases lt_or_ge a b with hab | hba
  · have h' : ContDiffOn ℝ 1 (derivWithin f (Icc a b)) (Icc a b) :=
      h.derivWithin (uniqueDiffOn_Icc hab) (by norm_num; exact hn)
    obtain ⟨K, hK⟩ := h'.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
    have hv : BoundedVariationOn (derivWithin f (Icc a b)) (Icc a b) :=
      ne_top_of_le_ne_top (by finiteness) hK.eVariationOn_Icc_le
    refine hv.congr_of_finite (finite_singleton b |>.insert a) fun x hx ↦ ?_
    have hax : x ∈ Ioo a b := by
      simp only [mem_sdiff, mem_Icc, mem_insert_iff, mem_singleton_iff] at hx
      exact ⟨hx.1.1.lt_of_ne (by grind), hx.1.2.lt_of_ne (by grind)⟩
    exact (derivWithin_of_mem_nhds (Icc_mem_nhds hax.1 hax.2)).trans (hd hax).symm
  · exact BoundedVariationOn.of_subsingleton (subsingleton_Icc_of_ge hba)
