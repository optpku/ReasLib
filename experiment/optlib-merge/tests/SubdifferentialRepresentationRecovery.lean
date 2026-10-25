import ReasLib.Analysis.Calculus.Subdifferential.Frechet.EReal
import ReasLib.Analysis.Calculus.Subdifferential.Limiting.Representation
import experiment.«optlib-merge».tests.FrechetBasicRecovery
import experiment.«optlib-merge».tests.SubgradientViewRecovery
import experiment.«optlib-merge».tests.KLFoundationRecovery

open Set Filter Topology InnerProductSpace
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (f : E → ℝ) (x : E)
-- Original punctured-liminf definition, with all old type hypotheses retained.
example : OptlibRecovery.Frechet.f_subdifferential f x =
    (toDualMap ℝ E) ⁻¹' frechetSubdifferential (fun y => (f y : EReal)) x := by
  rw [frechetSubdifferential_coe,OptlibRecovery.Frechet.f_subdifferential_eq]
  rfl
-- Original sequential vector witnesses remain the primitive representation without completeness.
example : OptlibRecovery.Frechet.subdifferential f x =
    innerProductLimitingSubdifferentialAt f x :=
  OptlibRecovery.Frechet.subdifferential_eq f x
example [CompleteSpace E] (v : E) :
    v ∈ OptlibRecovery.Frechet.subdifferential f x ↔
      toDualMap ℝ E v ∈ strongLimitingSubdifferentialAt f x := by
  rw [OptlibRecovery.Frechet.subdifferential_eq]
  exact mem_innerProductLimitingSubdifferentialAt_iff
end
