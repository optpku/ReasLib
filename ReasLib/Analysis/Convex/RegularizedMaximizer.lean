module

public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Tactic.Ring

public section

namespace ReasLib.Convex

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The regularized linear objective `w ↦ ℓ w - φ w - μ * d₂ w` has at most one
maximizer in `Q₂` when `φ` is convex on `Q₂`, `d₂` is `1`-strongly convex
on `Q₂`, and `μ > 0`. -/
theorem eq_of_isMaxOn_regularizedLinear
    {Q₂ : Set E} (ℓ : E →L[ℝ] ℝ) {d₂ φ : E → ℝ}
    (hφ : ConvexOn ℝ Q₂ φ) (hd₂ : StrongConvexOn Q₂ 1 d₂) {μ : ℝ} (hμ : 0 < μ)
    {u v : E} (hu_mem : u ∈ Q₂) (hv_mem : v ∈ Q₂)
    (hu : IsMaxOn (fun w ↦ ℓ w - φ w - μ * d₂ w) Q₂ u)
    (hv : IsMaxOn (fun w ↦ ℓ w - φ w - μ * d₂ w) Q₂ v) :
    u = v := by
  have hμd₂ : StrictConvexOn ℝ Q₂ (fun w ↦ μ * d₂ w) := by
    have hd₂_strict : StrictConvexOn ℝ Q₂ d₂ :=
      hd₂.strictConvexOn zero_lt_one
    refine ⟨hd₂.1, ?_⟩
    intro x hx y hy hxy a b ha hb hab
    have hstrict := hd₂_strict.2 hx hy hxy ha hb hab
    calc
      μ * d₂ (a • x + b • y) < μ * (a • d₂ x + b • d₂ y) :=
        mul_lt_mul_of_pos_left hstrict hμ
      _ = a • (μ * d₂ x) + b • (μ * d₂ y) := by ring
  have hstrict :
      StrictConcaveOn ℝ Q₂ (fun w ↦ ℓ w - φ w - μ * d₂ w) :=
    (ℓ.toLinearMap.concaveOn hd₂.1).sub hφ |>.sub_strictConvexOn hμd₂
  exact hstrict.eq_of_isMaxOn hu hv hu_mem hv_mem

end

end ReasLib.Convex
