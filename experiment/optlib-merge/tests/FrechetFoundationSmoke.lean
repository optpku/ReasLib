import ReasLib
import experiment.«optlib-merge».tests.FrechetFoundationRecovery
noncomputable section
open Set Filter Topology InnerProductSpace
-- A smooth nonconvex function has a local Frechet support at zero.
example : (0 : ℝ) ∈ innerProductFrechetSubdifferentialAt (fun y : ℝ => -y^2) 0 := by
  rw [mem_innerProductFrechetSubdifferentialAt_iff]
  intro ε hε
  have hn : ∀ᶠ y : ℝ in 𝓝 0, ‖y‖ < ε :=
    (continuous_norm.tendsto 0).eventually (gt_mem_nhds (by simpa using hε))
  filter_upwards [hn] with y hy
  simp only [sub_zero, zero_pow (by decide : 2 ≠ 0), neg_zero, inner_zero_left,
    Real.norm_eq_abs] at hy ⊢
  nlinarith [sq_abs y, abs_nonneg y]
-- Its global convex-support set does not contain zero: the notions must remain distinct.
example : (0 : StrongDual ℝ ℝ) ∉ subdifferentialWithinAt (fun y : ℝ => -y^2) univ 0 := by
  intro h
  have hh := mem_subdifferentialWithinAt.mp h 1 (mem_univ 1)
  norm_num at hh
-- The original punctured-liminf representation remains valid in zero dimension.
example (f : EuclideanSpace ℝ (Fin 0) → ℝ) (x u : EuclideanSpace ℝ (Fin 0)) :
    u ∈ OptlibRecovery.Frechet.f_subdifferential f x := by
  rw [OptlibRecovery.Frechet.f_subdifferential_eq, mem_innerProductFrechetSubdifferentialAt_iff]
  intro ε hε
  filter_upwards [] with y
  have hy : y = x := Subsingleton.elim _ _
  simp [hy]
-- The canonical dual definition also works in arbitrary real normed spaces with no inner product.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : StrongDual ℝ E) (x : E) : p ∈ frechetSubdifferentialAt (fun y => p y) x := by
  intro ε hε
  filter_upwards [] with y
  rw [map_sub]
  have he : p y-p x-(p y-p x) = 0 := by ring
  rw [he]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le) (norm_nonneg _)
