/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.StrongConvexity
public import ReasLib.Analysis.Convex.SubdifferentialExistence
public import ReasLib.Analysis.Convex.Subdifferential.Optimality
public import ReasLib.Topology.Semicontinuity.EReal
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Minimizers of extended-real strongly convex functions

A lower semicontinuous strongly convex extended-real function on a
finite-dimensional real inner-product space has a unique global minimizer
when its effective domain is nonempty. A subgradient at a finite point
gives a quadratic lower bound used for attainment. At a global minimizer,
the objective exceeds its minimum by at least half the modulus times
the squared distance, for every point in the effective domain.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 5.
-/

@[expose] public section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A proper lower-semicontinuous strongly convex extended-real-valued function on a finite-dimensional
real inner-product space has a unique global minimizer when its effective domain is nonempty. -/
theorem existsUnique_isMinOn_univ_of_closed_strongly_convex
    {f : E → EReal} {σ : ℝ} (hf : is_strongly_convex_function f σ)
    (hdom : (effective_domain f).Nonempty) (hclosed : LowerSemicontinuous f) :
    ∃! xStar : E, IsMinOn f Set.univ xStar := by
  have hproper : IsProperExtendedRealFunction f := ⟨hf.ne_bot, hdom⟩
  have hconv : is_convex_function f := isConvexFunction_of_isStronglyConvex hf
  obtain ⟨x0, hx0, hg_nonempty⟩ :=
    exists_subdifferentiable_point_in_effective_domain_of_convex
      f hconv hdom
  obtain ⟨g, hg⟩ := hg_nonempty
  have hlevel :
      ∀ a : ℝ, Bornology.IsBounded {x | f x ≤ (a : EReal)} :=
    boundedRealSublevelSets_of_stronglyConvexSubgradient hf x0 hx0 hg
  obtain ⟨xStar, hxStar, hxStarMin⟩ :=
    exists_isMinOn_univ_of_bounded_real_sublevelSets f hproper hclosed hlevel
  refine ⟨xStar, hxStarMin, ?_⟩
  intro y hy
  have hstrict :
      StrictConvexOn ℝ (effective_domain f) (fun z ↦ (f z).toReal) :=
    (strongConvexOn_toReal_of_is_strongly_convex_function hf).strictConvexOn hf.sigma_pos
  have hy_zero : (0 : Module.Dual ℝ E) ∈ ∂ f(y) :=
    (isMinOn_univ_iff_zero_mem_subdifferential (f := f) hdom).mp hy
  have hy_dom : y ∈ effective_domain f := (mem_subdifferential.mp hy_zero).1
  have hxStarMinReal :
      IsMinOn (fun z ↦ (f z).toReal) (effective_domain f) xStar := by
    rw [isMinOn_iff]
    intro z hz
    have hxStar_coe : (((f xStar).toReal : ℝ) : EReal) = f xStar := by
      exact EReal.coe_toReal (ne_of_lt (mem_effective_domain.mp hxStar)) (hf.ne_bot xStar)
    have hz_coe : (((f z).toReal : ℝ) : EReal) = f z := by
      exact EReal.coe_toReal (ne_of_lt (mem_effective_domain.mp hz)) (hf.ne_bot z)
    have hmin : f xStar ≤ f z := (isMinOn_iff.mp hxStarMin) z (by simp)
    rw [← hxStar_coe, ← hz_coe] at hmin
    exact_mod_cast hmin
  have hyMinReal :
      IsMinOn (fun z ↦ (f z).toReal) (effective_domain f) y := by
    rw [isMinOn_iff]
    intro z hz
    have hy_coe : (((f y).toReal : ℝ) : EReal) = f y := by
      exact EReal.coe_toReal (ne_of_lt (mem_effective_domain.mp hy_dom)) (hf.ne_bot y)
    have hz_coe : (((f z).toReal : ℝ) : EReal) = f z := by
      exact EReal.coe_toReal (ne_of_lt (mem_effective_domain.mp hz)) (hf.ne_bot z)
    have hmin : f y ≤ f z := (isMinOn_iff.mp hy) z (by simp)
    rw [← hy_coe, ← hz_coe] at hmin
    exact_mod_cast hmin
  exact (StrictConvexOn.eq_of_isMinOn (x := xStar) (y := y) hstrict
    hxStarMinReal hyMinReal hxStar hy_dom).symm

/-- A global minimizer of a strongly convex extended-real-valued function satisfies the quadratic
lower growth bound on every point in its effective domain. -/
theorem lower_quadratic_bound_of_isMinOn_of_strongly_convex
    {f : E → EReal} {σ : ℝ} (hf : is_strongly_convex_function f σ)
    (xStar : E) (hxStar : IsMinOn f Set.univ xStar) (x : E) (hx : x ∈ effective_domain f) :
    f x ≥ f xStar + ((((σ / 2) * ‖x - xStar‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
  have hzero : (0 : Module.Dual ℝ E) ∈ ∂ f(xStar) :=
    (isMinOn_univ_iff_zero_mem_subdifferential (f := f) ⟨x, hx⟩).mp hxStar
  have hquad :=
    strongConvexSubgradientLowerBound hf.sigma_pos hf.ne_bot
      (strongConvexOn_toReal_of_is_strongly_convex_function hf)
  simpa using hquad xStar (0 : Module.Dual ℝ E) hzero x hx

end
