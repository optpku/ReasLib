import ReasLib
import experiment.«optlib-merge».tests.FrechetConvexRecovery
noncomputable section
open Set Filter Topology InnerProductSpace
-- A local Frechet support of a convex objective is global, even without an inner product.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} {p : StrongDual ℝ E} (hf : ConvexOn ℝ univ f)
    (hp : p ∈ frechetSubdifferentialAt f x) (y : E) : f x+p (y-x) ≤ f y := by
  rw [hf.frechetSubdifferentialAt_eq_subdifferentialAt, ←subdifferentialWithinAt_univ] at hp
  exact hp y (mem_univ y)
-- The bridge handles a nonsmooth convex function; no differentiability premise is needed.
example : (1 : ℝ) ∈ innerProductFrechetSubdifferentialAt abs 0 := by
  have hc : ConvexOn ℝ univ (abs : ℝ → ℝ) := by
    simpa only [Real.norm_eq_abs] using (convexOn_univ_norm (E := ℝ))
  change toDualMap ℝ ℝ 1 ∈ frechetSubdifferentialAt abs 0
  rw [hc.frechetSubdifferentialAt_eq_subdifferentialAt, ←subdifferentialWithinAt_univ]
  intro y hy
  simpa only [abs_zero, sub_zero, toDualMap_apply_apply, Real.inner_apply, one_mul, zero_add] using le_abs_self y
-- Opposite supports must cancel, for a possibly nonconvex function on any real normed space.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x : E}
    {p q : StrongDual ℝ E} (hp : p ∈ frechetSubdifferentialAt f x)
    (hq : q ∈ frechetSubdifferentialAt (-f) x) : p+q = 0 := by
  rw [eq_neg_of_mem_frechetSubdifferentialAt_neg hp hq, neg_add_cancel]
