/-
Integration reference: https://github.com/lsernau/grh-lean
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Strong integrals of bounded operators

Only the orbits have to be integrable. In particular the family need not be
measurable in the operator norm. The closed graph theorem supplies the bound
for the map into L¹, before taking the integral.
-/

public section

noncomputable section

open Function MeasureTheory Filter
open scoped Topology

variable {𝕜 Y X Z : Type*} [NontriviallyNormedField 𝕜] [MeasurableSpace Y]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
  (μ : Measure Y) (F : Y → X →L[𝕜] Z)

/-- The map sending a vector to its orbit, viewed as an element of L¹. -/
def ContinuousLinearMap.orbitToL1 [CompleteSpace X] [CompleteSpace Z]
    (h : ∀ x, Integrable (F · x) μ) : X →L[𝕜] (Y →₁[μ] Z) := by
  let T : X →ₗ[𝕜] (Y →₁[μ] Z) :=
    { toFun := fun x => (h x).toL1 _
      map_add' := fun x y => by
        simp only [map_add]
        exact Integrable.toL1_add _ _ (h x) (h y)
      map_smul' := fun c x => by
        simp only [map_smul, RingHom.id_apply]
        exact Integrable.toL1_smul _ (h x) c }
  refine .ofSeqClosedGraph (g := T) fun u x v hu hv => ?_
  obtain ⟨_, hsub, hae⟩ := ((tendstoInMeasure_of_tendsto_Lp hv).congr_left
    (fun n => (h (u n)).coeFn_toL1)).exists_seq_tendsto_ae'
  exact Lp.ext ((h x).coeFn_toL1.trans (hae.mono fun y hy =>
    tendsto_nhds_unique ((F y).continuous.seqContinuous (hu.comp hsub)) hy)).symm

namespace ContinuousLinearMap

variable [NormedSpace ℝ Z]

/-- Integrate a family of bounded operators in the strong operator topology.
The value is unspecified if the integrated orbits do not define a bounded operator. -/
protected def strongIntegral : X →L[𝕜] Z := invFun (⇑) (∫ y, F y · ∂μ)

/-- Evaluate a strong integral by integrating a single orbit. -/
protected theorem strongIntegral_apply [CompleteSpace X] [CompleteSpace Z] [SMulCommClass ℝ 𝕜 Z]
    (h : ∀ x, Integrable (F · x) μ) (x : X) :
    ContinuousLinearMap.strongIntegral μ F x = ∫ y, F y x ∂μ := by
  let T := ContinuousLinearMap.orbitToL1 μ F h
  refine congrFun (invFun_eq ⟨(L1.integralCLM' 𝕜).comp T, ?_⟩) x
  funext v
  rw [MeasureTheory.integral_eq _ (h v), L1.integral_eq' 𝕜]
  rfl

end ContinuousLinearMap

/-- Integrating point evaluations of a continuous function gives its Bochner integral.
Only the evaluation orbits need to be measurable. -/
theorem ContinuousMap.strongIntegral_eval [TopologicalSpace Y] [CompactSpace Y]
    [OpensMeasurableSpace Y] [IsFiniteMeasure μ] [NormedSpace ℝ Z] [CompleteSpace Z]
    [SMulCommClass ℝ 𝕜 Z] (f : C(Y, Z)) :
    ContinuousLinearMap.strongIntegral μ (ContinuousMap.evalCLM 𝕜) f = ∫ y, f y ∂μ :=
  ContinuousLinearMap.strongIntegral_apply _ _
    (fun g => g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)) f
