/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Family.Continuity
import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.Metric.LeviCivita
import ReasLib.Geometry.DifferentialGeometry.Geometry.Connection.ChartBridge.Curvature.BasisIdentityOffCenter

/-! # Continuity of curvature tensors from local coordinate data -/

noncomputable section

open Bundle Set
open scoped Manifold Topology ContDiff
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

namespace DifferentialGeometry.PDE.RicciFlow

theorem rm04_coord_eq
    (g : SmoothRiemannianMetric I M) (x₀ : M)
    (idx : Fin 4 → Fin (Module.finrank ℝ E)) {x : M}
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) x₀) :
    DifferentialGeometry.Geometry.Curvature.metricRm04At (I := I) g x
        (fun k : Fin 4 => chartBasisVecFiber (I := I) x₀ (idx k) x)
      = ∑ l : Fin (Module.finrank ℝ E),
          chartRiemannTensor (I := I) g x₀ (idx 2) (idx 0) (idx 1) l (extChartAt I x₀ x) *
            chartGramMatrix (I := I) g x₀ x (idx 3) l := by
  have hcov := leviCivita_contMDiffCovariantDerivativeLocally (I := I) g
  have hvec : (fun k : Fin 4 => chartBasisVecFiber (I := I) x₀ (idx k) x)
      = DifferentialGeometry.Geometry.Curvature.vec4
          (chartBasisVecFiber (I := I) x₀ (idx 0) x)
          (chartBasisVecFiber (I := I) x₀ (idx 1) x)
          (chartBasisVecFiber (I := I) x₀ (idx 2) x)
          (chartBasisVecFiber (I := I) x₀ (idx 3) x) := by
    funext k; fin_cases k <;> rfl
  rw [hvec, metricRm04At_eq_riemannCurvature04At,
    CovariantDerivative.riemannCurvature04At_apply_const,
    connectionRiemannCurvatureField_tangentConst_eq_riemannOp (cov := LeviCivita (I := I) g) (hcov := hcov),
    riemannOp_chartBasisVec_alpha_eq (I := I) g x₀ (idx 2) (idx 0) (idx 1) hx, map_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [map_smul, smul_eq_mul, ← chartGramMatrix_apply]

end DifferentialGeometry.PDE.RicciFlow

namespace DifferentialGeometry.Geometry.Curvature

variable {K : Set ℝ}

lemma metricRicciAt_apply_pair (g : SmoothRiemannianMetric I M) (x : M) (v w : TangentSpace I x) :
    metricRicciAt g x ![v, w] = ricciTensor g x v w := by
  rw [← metricRicciAt_apply_eq_ricciTensor]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Continuity of Ricci coefficients in a neighborhood of each chart center
suffices for continuity as a rank-two tensor. -/
theorem metricRicciAt_continuous_of_chart (g : ℝ → SmoothRiemannianMetric I M)
    (N : M → Set M) (hN : ∀ a, N a ∈ 𝓝 a)
    (hg : ∀ a, N a ⊆ chartLeviCivitaGoodSet (I := I) a)
    (h : ∀ a i j, ContinuousOn (fun q : ℝ × M =>
      chartRicciTensor (g q.1) a i j (extChartAt I a q.2)) (K ×ˢ N a)) :
    tensor0SFamilyContinuousOnSet (I := I) 2 K (fun t x => metricRicciAt (g t) x) := by
  apply tensor0SFamilyContinuousOnSet_of_chartBasisComp_on _ N hN
  intro a idx
  refine (h a (idx 0) (idx 1)).congr ?_
  intro q hq
  have hv : (fun k : Fin 2 => chartBasisVecFiber (I := I) a (idx k) q.2) =
      ![chartBasisVecFiber (I := I) a (idx 0) q.2, chartBasisVecFiber (I := I) a (idx 1) q.2] := by
    funext k
    fin_cases k <;> rfl
  dsimp only
  rw [hv, metricRicciAt_apply_pair]
  exact ricciTensor_chartBasisVec_alpha_eq (g q.1) a _ _ (hg a hq.2)

/-- Lower the last index of a continuous family of curvature components
using the continuously varying Gram matrix. -/
theorem metricRm04At_continuous_of_chart (g : ℝ → SmoothRiemannianMetric I M)
    (N : M → Set M) (hN : ∀ a, N a ∈ 𝓝 a)
    (hg : ∀ a, N a ⊆ chartLeviCivitaGoodSet (I := I) a)
    (hR : ∀ a i j k l, ContinuousOn (fun q : ℝ × M =>
      chartRiemannTensor (g q.1) a i j k l (extChartAt I a q.2)) (K ×ˢ N a))
    (hG : ∀ a i j, ContinuousOn (fun q : ℝ × M => chartGramMatrix (g q.1) a q.2 i j) (K ×ˢ N a)) :
    tensor0SFamilyContinuousOnSet (I := I) 4 K (fun t x => metricRm04At (g t) x) := by
  apply tensor0SFamilyContinuousOnSet_of_chartBasisComp_on _ N hN
  intro a idx
  refine ContinuousOn.congr ?_ fun q hq =>
    PDE.RicciFlow.rm04_coord_eq (g q.1) a idx (hg a hq.2)
  exact continuousOn_finsetSum _ fun l _ =>
    (hR a (idx 2) (idx 0) (idx 1) l).mul (hG a (idx 3) l)

end DifferentialGeometry.Geometry.Curvature
