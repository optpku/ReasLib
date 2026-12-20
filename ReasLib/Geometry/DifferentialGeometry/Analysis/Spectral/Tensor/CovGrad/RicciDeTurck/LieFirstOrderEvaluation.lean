/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.LieHigherOrderCoefficientField

/-!
# The first-order DeTurck Lie coefficient in model coordinates

The first-order action is the interior product along the DeTurck vector,
two transposed evaluations of the same core, and a Koszul trace. Its
fiber formula serves both pointwise Sobolev estimates and applications
of the coefficient field to smooth sections.
-/

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.PDE.DeTurck.RicciLinearization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [BoundarylessManifold I M] [T2Space M] in
private lemma connectionDifferenceFib_toModel_eval (g₁ g₀ : SmoothRiemannianMetric I M) (x : M)
    (om : Tensor0SBundle.Tensor0SSpace 1 I x) (w : Fin 2 → E) :
    Tensor0SBundle.Tensor0SSpace.toModel
        ((show Tensor0SBundle.Tensor0SSpace 1 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
          connectionDifferenceFib (I := I) g₁ g₀ x) om) w =
      Tensor0SBundle.Tensor0SSpace.toModel om
        (fun _ : Fin 1 => tangentSpaceModelContinuousLinearEquiv (I := I) x
          (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 0))
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 1)))) := rfl

omit [BoundarylessManifold I M] [T2Space M] in
private lemma deTurckLiePairTraceFib_toModel_eval (g₁ gA gB : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 6)) (x : M) (D : Tensor0SBundle.Tensor0SSpace 3 I x)
    (w : Fin 2 → E) :
    Tensor0SBundle.Tensor0SSpace.toModel
        (deTurckLiePairTraceFib (I := I) g₁ σ x
          (metricConnectionDifferenceLoweredFib (I := I) g₁ gA gB x) D) w =
      ∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        ContinuousMultilinearMap.domDomCongr σ
          (Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) 3 3
            (Tensor0SBundle.Tensor0SSpace.toModel D)
            (Tensor0SBundle.Tensor0SSpace.toModel
              (metricConnectionDifferenceLoweredFib (I := I) g₁ gA gB x)))
          (Fin.cons (cometricLmodel (I := I) g₁ x
              (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis l)))
            (Fin.cons ((Module.finBasis ℝ E) l)
              (Fin.cons (cometricLmodel (I := I) g₁ x
                  (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                    ((Module.finBasis ℝ E).cDualBasis k)))
                (Fin.cons ((Module.finBasis ℝ E) k) w)))) := by
  rw [deTurckLiePairTraceFib, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.rightProductContinuousLinearMap_apply, DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.reindexContinuousLinearMap_apply,
    Tensor0SSpace.toModel_ofModel, cometricDoubleTraceFib_toModel,
    cometricDoubleTraceFib_toModel, Tensor0SSpace.toModel_ofModel]
  simp only [modelDoubleTrace_apply]

omit [BoundarylessManifold I M] [T2Space M] in
private lemma deTurckLieKoszulTraceFib_toModel_eval (g₀ g₁ : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 3)) (x : M) (D : Tensor0SBundle.Tensor0SSpace 3 I x)
    (w : Fin 2 → E) :
    Tensor0SBundle.Tensor0SSpace.toModel
        (deTurckLieKoszulTraceFib (I := I) g₀ g₁ σ x D) w =
      ∑ k : Fin (Module.finrank ℝ E),
        ContinuousMultilinearMap.domDomCongr σ (Tensor0SBundle.Tensor0SSpace.toModel D)
          ![cometricLmodel (I := I) g₁ x
              (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k)),
            (Module.finBasis ℝ E) k,
            tangentSpaceModelContinuousLinearEquiv (I := I) x
              (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 0))
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 1)))] := by
  rw [deTurckLieKoszulTraceFib, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    connectionDifferenceFib_toModel_eval, cometricDoubleTraceFib_toModel, DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.reindexContinuousLinearMap_apply,
    Tensor0SSpace.toModel_ofModel, modelDoubleTrace_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine congrArg _ ?_
  funext i
  fin_cases i <;> rfl

/-- The unsymmetrized contraction part of the first-order coefficient. -/
noncomputable def deTurckLieFirstOrderCoreModel (g₀ g₁ g_bg : SmoothRiemannianMetric I M)
    (x : M) (T : Tensor0SModel 3 ℝ E) (a b : E) : ℝ :=
  let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
  let basis := Module.finBasis ℝ E
  let raised (k : Fin (Module.finrank ℝ E)) :=
    cometricLmodel (I := I) g₁ x (modelCovectorOfCLM (𝕜 := ℝ) (E := E) (basis.cDualBasis k))
  let diff (g : SmoothRiemannianMetric I M) (u v : E) :=
    PDE.DeTurck.connectionDifference (I := I) g₁ g x (e.symm u) (e.symm v)
  let γ (g : SmoothRiemannianMetric I M) (u v w : E) :=
    g₁.inner x (diff g u v) (e.symm w)
  (∑ k, ∑ l, T ![a, raised l, raised k] * γ g₀ b (basis l) (basis k))
    - (∑ k, ∑ l, T ![a, raised l, raised k] * γ g_bg (basis l) (basis k) b)
    - T ![a, b, e ((PDE.DeTurck.deTurckVF (I := I) g₁ g₀ : Π y : M, TangentSpace I y) x)]
    - (∑ k, ∑ l, T ![raised l, b, raised k] * γ g₀ a (basis k) (basis l))
    - (∑ k, T ![raised k, e (diff g₀ a b), basis k])
    - (∑ k, ∑ l, T ![raised l, b, raised k] * γ g₀ a (basis l) (basis k))

private lemma deTurckLieFirstOrderCoreFib_toModel_eval (g₀ g₁ g_bg : SmoothRiemannianMetric I M)
    (x : M) (D : Tensor0SBundle.Tensor0SSpace 3 I x) (w : Fin 2 → E) :
    Tensor0SBundle.Tensor0SSpace.toModel
        (deTurckLieFirstOrderCoreFib (I := I) g₀ g₁ g_bg x D) w =
      deTurckLieFirstOrderCoreModel (I := I) g₀ g₁ g_bg x (Tensor0SSpace.toModel D) (w 0) (w 1) := by
  have hw : w = ![w 0, w 1] := by funext i; fin_cases i <;> rfl
  conv_lhs => rw [hw]
  generalize w 0 = a, w 1 = b
  simp only [deTurckLieFirstOrderCoreModel, deTurckLieFirstOrderCoreFib, sub_apply,
    ContinuousLinearMap.comp_apply, Tensor0SSpace.toModel_sub]
  refine congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·)
    (congrArg₂ (· - ·) (congrArg₂ (· - ·) ?_ ?_) ?interior) ?_) ?trace) ?_
  case interior =>
    rw [Tensor0SBundle.toModel_interiorProduct_apply, Tensor0SSpace.reindexContinuousLinearMap_apply,
      Tensor0SSpace.toModel_ofModel, ContinuousMultilinearMap.domDomCongr_apply]
    exact congrArg (Tensor0SSpace.toModel D) (by funext i; fin_cases i <;> rfl)
  case trace =>
    rw [deTurckLieKoszulTraceFib_toModel_eval]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ContinuousMultilinearMap.domDomCongr_apply]
    exact congrArg (Tensor0SSpace.toModel D) (by funext i; fin_cases i <;> rfl)
  all_goals
    rw [deTurckLiePairTraceFib_toModel_eval]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [ContinuousMultilinearMap.domDomCongr_apply,
      Bundle.continuousMultilinearMap.modelProduct_apply]
    congr 1
    exact congrArg (Tensor0SSpace.toModel D) (by funext i; fin_cases i <;> rfl)

private lemma deTurckLieFirstOrder_swapCore_eval (g₀ g₁ g_bg : SmoothRiemannianMetric I M)
    (x : M) (D : Tensor0SBundle.Tensor0SSpace 3 I x) (v : Fin 2 → E) :
    Tensor0SBundle.Tensor0SSpace.toModel
        (DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.reindexContinuousLinearMap (I := I) 2 (Equiv.swap (0 : Fin 2) 1) x
          (deTurckLieFirstOrderCoreFib (I := I) g₀ g₁ g_bg x D)) v =
      Tensor0SBundle.Tensor0SSpace.toModel
        (deTurckLieFirstOrderCoreFib (I := I) g₀ g₁ g_bg x D) ![v 1, v 0] := by
  rw [DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.reindexContinuousLinearMap_apply, Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  exact congrArg (fun t : Fin 2 → E => Tensor0SBundle.Tensor0SSpace.toModel
    (deTurckLieFirstOrderCoreFib (I := I) g₀ g₁ g_bg x D) t)
    (by funext i; fin_cases i <;> rfl)

private lemma deTurckLieFirstOrder_interiorProduct_eval (g₁ g_bg : SmoothRiemannianMetric I M)
    (x : M) (D : Tensor0SBundle.Tensor0SSpace 3 I x) (v : Fin 2 → E) :
    Tensor0SBundle.Tensor0SSpace.toModel
        (Tensor0SBundle.interiorProduct (𝕜 := ℝ) (I := I) 2 x
          ((PDE.DeTurck.deTurckVF (I := I) g₁ g_bg : Π y : M, TangentSpace I y) x) D) v =
      Tensor0SBundle.Tensor0SSpace.toModel D
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x
            ((PDE.DeTurck.deTurckVF (I := I) g₁ g_bg : Π y : M, TangentSpace I y) x),
          v 0, v 1] := by
  rw [Tensor0SBundle.toModel_interiorProduct_apply]
  exact congrArg (fun t : Fin 3 → E => Tensor0SBundle.Tensor0SSpace.toModel D t)
    (by funext i; fin_cases i <;> rfl)

omit [BoundarylessManifold I M] [T2Space M] in
private lemma deTurckLieFirstOrder_koszulZero_eval (g₀ g₁ : SmoothRiemannianMetric I M)
    (x : M) (D : Tensor0SBundle.Tensor0SSpace 3 I x) (v : Fin 2 → E) :
    Tensor0SBundle.Tensor0SSpace.toModel
        (deTurckLieKoszulTraceFib (I := I) g₀ g₁ deTurckLieFirstOrderKoszulZeroPerm x D) v =
      ∑ k : Fin (Module.finrank ℝ E),
        Tensor0SBundle.Tensor0SSpace.toModel D
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x
              (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1))),
            cometricLmodel (I := I) g₁ x
              (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k)),
            (Module.finBasis ℝ E) k] := by
  rw [deTurckLieKoszulTraceFib_toModel_eval]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ContinuousMultilinearMap.domDomCongr_apply]
  exact congrArg (fun t : Fin 3 → E => Tensor0SBundle.Tensor0SSpace.toModel D t)
    (by funext i; fin_cases i <;> rfl)

/-- First-order action on a single covariant tensor, before choosing a section. -/
theorem deTurckLieFirstOrderFib_toModel_eval (g₀ g₁ g_bg : SmoothRiemannianMetric I M)
    (x : M) (D : Tensor0SSpace 3 I x) (v : Fin 2 → E) :
    Tensor0SSpace.toModel (deTurckLieFirstOrderFib (I := I) g₀ g₁ g_bg x D) v =
      Tensor0SSpace.toModel D
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x
              ((PDE.DeTurck.deTurckVF (I := I) g₁ g_bg : Π y : M, TangentSpace I y) x),
            v 0, v 1]
      + deTurckLieFirstOrderCoreModel (I := I) g₀ g₁ g_bg x (Tensor0SSpace.toModel D) (v 0) (v 1)
      + deTurckLieFirstOrderCoreModel (I := I) g₀ g₁ g_bg x (Tensor0SSpace.toModel D) (v 1) (v 0)
      + ∑ k : Fin (Module.finrank ℝ E),
          Tensor0SSpace.toModel D
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x
                (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
                  ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
                  ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1))),
              cometricLmodel (I := I) g₁ x
                (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                  ((Module.finBasis ℝ E).cDualBasis k)),
              (Module.finBasis ℝ E) k] := by
  rw [deTurckLieFirstOrderFib]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    Tensor0SSpace.toModel_add]
  rw [deTurckLieFirstOrder_interiorProduct_eval, deTurckLieFirstOrderCoreFib_toModel_eval,
    deTurckLieFirstOrder_swapCore_eval, deTurckLieFirstOrderCoreFib_toModel_eval,
    deTurckLieFirstOrder_koszulZero_eval]
  rfl

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry
