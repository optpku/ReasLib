/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.ERealDifferentiability
public import ReasLib.Analysis.Convex.EffectiveDomain
public import ReasLib.Optimization.Optimality.StationaryPoint
public import ReasLib.Optimization.Algorithms.ProximalGradient.Stationarity

/-!
# Optimality for convex composite objectives

For the sum of two extended-real-valued functions, minimization can be restricted
to the effective domain of the second summand when the first never takes `-∞`.

In a finite-dimensional real inner product space, let the first summand be
convex with a smooth real representative on the interior of its effective
domain. If the second is proper, lower semicontinuous and convex, with effective
domain contained in that interior, the proximal gradient mapping vanishes at a
point of the second summand's domain exactly when it globally minimizes the sum.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 10.
-/

@[expose] public section

noncomputable section

universe u

open scoped Gradient

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An extended-real-valued function avoiding `-∞` is differentiable at every point in the
interior of its effective domain when its real representative is smooth there. -/
theorem is_differentiable_at_of_mem_interior_effective_domain
    {f : E → EReal} (hf_ne_bot : ∀ y, f y ≠ ⊥) {Lf : NNReal}
    (hf_smooth : is_l_smooth_on (fun y ↦ (f y).toReal) (interior (effective_domain f)) Lf)
    {x : E} (hx : x ∈ interior (effective_domain f)) :
    is_differentiable_at f x := by
  simpa [is_differentiable_at, finite_domain_eq_effective_domain hf_ne_bot] using
    ⟨hx, hf_smooth.1 x hx⟩

end

section

variable {E : Type u}
variable {f g : E → EReal}

/-- If the first summand avoids `-∞`, minimizing its pointwise sum with `g` on all of `E` is
 equivalent to minimizing on the effective domain of `g`. -/
theorem isMinOn_composite_model_objective_univ_iff_isMinOn_effective_domain
    (hf_ne_bot : ∀ y, f y ≠ ⊥) {xStar : E} :
    IsMinOn (f + g) Set.univ xStar ↔ IsMinOn (f + g) (effective_domain g) xStar := by
  rw [isMinOn_univ_iff, isMinOn_iff]
  constructor
  · intro hxMin y _
    exact hxMin y
  · intro hxMin y
    by_cases hy : y ∈ effective_domain g
    · exact hxMin y hy
    · have hgy_top : g y = ⊤ := by
        exact le_antisymm le_top (not_lt.mp (by simpa using hy))
      have hobjective_top : (f + g) y = ⊤ := by
        simp [hgy_top, hf_ne_bot y]
      rw [hobjective_top]
      exact le_top

end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- If `g` is proper, lower semicontinuous, and convex, `effective_domain g ⊆ interior
(effective_domain f)`, `f` avoids `-∞`, `f` is smooth on `interior (effective_domain f)`, and
`f` is convex, then for `xStar ∈ effective_domain g`, the gradient mapping vanishes at
`xStar` exactly when `xStar` globally minimizes the pointwise sum `f + g`. -/
theorem gradient_mapping_eq_zero_iff_optimal_composite_model_objective
    (f g : E → EReal) (hf_ne_bot : ∀ y, f y ≠ ⊥)
    [IsProperExtendedRealFunction g] [Fact (LowerSemicontinuous g)]
    [Fact (is_convex_function g)] (Lf : NNReal)
    (hg_effective_domain_subset_interior_f_effective_domain :
      effective_domain g ⊆ interior (effective_domain f))
    (hf_toReal_smooth_on_interior_effective_domain :
      is_l_smooth_on (fun y ↦ (f y).toReal) (interior (effective_domain f)) Lf)
    (hf_convex : is_convex_function f) (L : PosReal) {xStar : E}
    (hxStar : xStar ∈ effective_domain g) :
    G[L, f, g] ⟨xStar, hg_effective_domain_subset_interior_f_effective_domain hxStar⟩ = 0 ↔
      IsMinOn (f + g) Set.univ xStar := by
  let xStarInterior :=
    (⟨xStar, hg_effective_domain_subset_interior_f_effective_domain hxStar⟩ :
      interior (effective_domain f))
  have hdiff : is_differentiable_at f xStar :=
    is_differentiable_at_of_mem_interior_effective_domain
      hf_ne_bot
      hf_toReal_smooth_on_interior_effective_domain
      xStarInterior.property
  have hf_effective_domain_nonempty : (effective_domain f).Nonempty := by
    rcases (inferInstance : IsProperExtendedRealFunction g).effective_domain_nonempty with
      ⟨x, hx⟩
    exact ⟨x, interior_subset (hg_effective_domain_subset_interior_f_effective_domain hx)⟩
  have hfproper : IsProperExtendedRealFunction f :=
    { ne_bot := hf_ne_bot
      effective_domain_nonempty := hf_effective_domain_nonempty }
  have hgradient :
      G[L, f, g] xStarInterior = 0 ↔ is_stationary_point f g xStar := by
    have hgradient' :
        G[L, f, g] xStarInterior = 0 ↔ is_stationary_point f g (xStarInterior : E) :=
      gradient_mapping_eq_zero_iff_is_stationary_point L xStarInterior hdiff
    simpa [xStarInterior] using hgradient'
  have hg_convex : is_convex_function g := ‹Fact (is_convex_function g)›.1
  have hfinite_dom :
      effective_domain g ⊆ interior (finite_domain f) := by
    simpa [finite_domain_eq_effective_domain hf_ne_bot] using
      hg_effective_domain_subset_interior_f_effective_domain
  have hoptimal :
      IsMinOn (f + g) (effective_domain g) xStar ↔
        is_stationary_point f g xStar :=
    isMinOn_iff_is_stationary_point
      hfproper
      (inferInstance : IsProperExtendedRealFunction g)
      hg_convex
      hfinite_dom
      hxStar
      hdiff
      hf_convex
  calc
    G[L, f, g] ⟨xStar, hg_effective_domain_subset_interior_f_effective_domain hxStar⟩ = 0 ↔
        is_stationary_point f g xStar := by
          simpa [xStarInterior] using hgradient
    _ ↔ IsMinOn (f + g) (effective_domain g) xStar := hoptimal.symm
    _ ↔ IsMinOn (f + g) Set.univ xStar :=
      (isMinOn_composite_model_objective_univ_iff_isMinOn_effective_domain hf_ne_bot).symm

end
