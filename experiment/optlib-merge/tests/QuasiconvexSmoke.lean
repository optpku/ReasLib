import ReasLib
import experiment.«optlib-merge».tests.QuasiconvexRecovery
noncomputable section
open Set
-- A boundary point is allowed: only the sublevel segment matters.
example {f : ℝ → ℝ} {d : ℝ → ℝ →L[ℝ] ℝ} {x y : ℝ} (h : HasFDerivAt f (d x) x)
    (hx : x ∈ Icc 0 1) (hf : QuasiconvexOn ℝ (Icc 0 1) f)
    (hy : y ∈ Icc 0 1) (hle : f y ≤ f x) : d x (y-x) ≤ 0 :=
  OptlibRecovery.Quasiconvex.Quasiconvex_first_order_condition_right h hx hf y hy hle
-- Equal objective values are included, with no strict inequality assumption.
example {f : ℝ → ℝ} {d : ℝ → ℝ →L[ℝ] ℝ} {x y : ℝ} (h : HasFDerivAt f (d x) x)
    (hf : QuasiconvexOn ℝ univ f) (he : f y = f x) : d x (y-x) ≤ 0 :=
  OptlibRecovery.Quasiconvex.Quasiconvex_first_order_condition_right h (mem_univ x) hf y
    (mem_univ y) he.le
