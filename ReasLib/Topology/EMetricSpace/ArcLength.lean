/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.EMetricSpace.VariationOnFromTo
public import ReasLib.Topology.EMetricSpace.Variation

/-!
# Distance along a curve

The scalar variation controls distance in the target even in a space
with infinite distances. A Lipschitz curve has a length function with
the same Lipschitz constant.
-/

public section

open Set
open scoped ENNReal NNReal

variable {α X : Type*} [LinearOrder α] [PseudoEMetricSpace X]

theorem LocallyBoundedVariationOn.edist_variationOnFromTo {s : Set α} {f : α → X}
    (h : LocallyBoundedVariationOn f s) {a x y : α} (ha : a ∈ s) (hx : x ∈ s) (hy : y ∈ s)
    (hxy : x ≤ y) :
    edist (variationOnFromTo f s a x) (variationOnFromTo f s a y) =
      eVariationOn f (s ∩ Icc x y) := by
  rw [edist_comm, edist_dist, Real.dist_eq, variationOnFromTo.sub_right h ha hy hx,
    variationOnFromTo.eq_of_le f s hxy, ENNReal.abs_toReal, ENNReal.ofReal_toReal (h x y hx hy)]

theorem LocallyBoundedVariationOn.edist_le_variationOnFromTo {s : Set α} {f : α → X}
    (h : LocallyBoundedVariationOn f s) {a x y : α} (ha : a ∈ s) (hx : x ∈ s) (hy : y ∈ s) :
    edist (f x) (f y) ≤ edist (variationOnFromTo f s a x) (variationOnFromTo f s a y) := by
  wlog hxy : x ≤ y generalizing x y
  · rw [edist_comm, edist_comm (variationOnFromTo _ _ _ _)]
    exact this hy hx (le_of_not_ge hxy)
  rw [h.edist_variationOnFromTo ha hx hy hxy]
  exact eVariationOn.edist_le _ ⟨hx, left_mem_Icc.mpr hxy⟩ ⟨hy, right_mem_Icc.mpr hxy⟩

theorem LipschitzWith.variationOnFromTo {K : ℝ≥0} {γ : ℝ → X}
    (h : LipschitzWith K γ) (a : ℝ) :
    LipschitzWith K (_root_.variationOnFromTo γ univ a) := by
  intro x y
  wlog hxy : x ≤ y generalizing x y
  · rw [edist_comm, edist_comm x]
    exact this y x (le_of_not_ge hxy)
  rw [(h.locallyBoundedVariationOn univ).edist_variationOnFromTo
    (mem_univ a) (mem_univ _) (mem_univ _) hxy, univ_inter, edist_comm x, edist_dist, Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr hxy)]
  exact h.lipschitzOnWith.eVariationOn_Icc_le
