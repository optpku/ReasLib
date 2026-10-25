import ReasLib
import experiment.«optlib-merge».tests.LimitingSmoothRecovery
noncomputable section
open Set Filter Topology InnerProductSpace
-- A linear objective has its vector derivative as the limiting singleton,without completeness.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v x : E) :
    innerProductLimitingSubdifferentialAt (fun y => inner ℝ v y) x = {v} := by
  apply innerProductLimitingSubdifferentialAt_eq_singleton (grad := fun _ => v)
  · intro y
    exact (toDualMap ℝ E v).hasFDerivAt
  · exact continuous_const.continuousAt
-- Adding a linear functional transports an arbitrary nonconvex value-convergent witness.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {x z : E} (v : E) (hz : z ∈ innerProductLimitingSubdifferentialAt f x) :
    z+v ∈ innerProductLimitingSubdifferentialAt (fun y => f y+inner ℝ v y) x := by
  have hd (y : E) : HasFDerivAt (fun a => inner ℝ v a) (toDualMap ℝ E v) y :=
    (toDualMap ℝ E v).hasFDerivAt
  apply (mem_innerProductLimitingSubdifferentialAt_add_iff hd continuous_const.continuousAt).mpr
  simpa only [add_sub_cancel_right] using hz
-- The old Minkowski-shaped conclusion composes with the scalar derivative interface.
example (f : ℝ → ℝ) (x z : ℝ) :
    z ∈ OptlibRecovery.Frechet.subdifferential (f+id) x ↔
      ∃ zf ∈ OptlibRecovery.Frechet.subdifferential f x,
        ∃ zg ∈ OptlibRecovery.Frechet.subdifferential id x, z = zf+zg :=
  OptlibRecovery.Frechet.subdiff_add f id (fun _ => 1) x
    (fun y => by simpa using (hasDerivAt_id y).hasGradientAt) continuous_id continuous_const z
