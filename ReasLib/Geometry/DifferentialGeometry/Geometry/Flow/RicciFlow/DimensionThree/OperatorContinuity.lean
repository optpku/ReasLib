/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Analysis.Normed.Operator.Rank
import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.DimensionThree.ExteriorRank
import ReasLib.Analysis.InnerProductSpace.EigenvalueComparison
import Mathlib.Analysis.Matrix.Hermitian
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
import ReasLib.Geometry.DifferentialGeometry.Geometry.Connection.ChartFrame.RicciIdentitySmoothFrame
import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperator.Metric
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Family.Continuity

/-! # Continuous representatives of the curvature operator along a three-dimensional Ricci flow -/

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle Set Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology RealInnerProductSpace BigOperators
open scoped Matrix.Norms.Frobenius

open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The curvature operator has a continuous matrix representative on a spatial
neighborhood for the entire time interval. The basis may vary in space and time. -/
theorem exists_local_continuous_curvatureOperatorMatrixAt
    {T : ℝ} (hT : 0 < T)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    (hS : IsSolutionOn (I := I) S)
    (hdim : ∀ x : M, Module.finrank ℝ (TangentSpace I x) = 3) (α : M) :
    ∃ U : Set M, IsOpen U ∧ α ∈ U ∧
      ∃ m : ℝ × M → Matrix (Fin 3) (Fin 3) ℝ, ContinuousOn m (Icc 0 T ×ˢ U) ∧
        ∀ (t : ℝ) (x : M), x ∈ U → ∃ basis : Module.Basis (Fin 3) ℝ (TangentSpace I x),
          OrthonormalBasisAt (I := I) (S.base.metric t) x basis ∧
          m (t, x) = curvatureOperatorMatrixAt (I := I) x basis
            (metricAlgebraicCurvatureTensorAt (S.base.metric t) x) := by
  classical
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hdimE : Module.finrank ℝ E = 3 :=
    ((trivializationAt E (TangentSpace I) α).linearEquivAt ℝ α
      (mem_baseSet_trivializationAt E (TangentSpace I) α)).finrank_eq.symm.trans (hdim α)
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hdimE]; decide⟩
  let idx := finCongr hdimE.symm
  let U := smoothOrthoOpen (I := I) (M := M) α
  let e (i : Fin 3) (q : ℝ × M) :=
    chartFrameNorm (I := I) (S.base.metric q.1) α (idx i) q.2
  let m (q : ℝ × M) : Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
    tensor04StandardAt (I := I) (S.base.rm04 q.1 q.2)
      (e (bivectorIndex3 i).1 q) (e (bivectorIndex3 i).2 q)
      (e (bivectorIndex3 j).2 q) (e (bivectorIndex3 j).1 q)
  refine ⟨U, smoothOrthoOpen_open α, mem_smoothOrthoOpen α, m, ?_, ?_⟩
  · have hG : tensor0SFamilyContinuousOnSet (I := I) 2 (Icc 0 T)
        (fun t x => metricTensorField (I := I) (S.base.metric t) x) :=
      hS.smoothMetric.metricTensor_cont.mono (fun _ ht => ht)
    have he (a : Fin 3) : ContinuousOn (fun q : ℝ × M =>
        TotalSpace.mk' E (E := TangentSpace I) q.2 (e a q)) (Icc 0 T ×ˢ U) :=
      chartFrameNorm_continuousOn_metricFamily S.base.metric hG α (idx a)
    have hA : tensor0SFamilyContinuousOnSet (I := I) 4 (Icc 0 T)
        (fun t x => S.base.rm04 t x) := hS.rm04Cont.mono (fun _ ht => ht)
    have hentry (a b c d : Fin 3) : ContinuousOn (fun q : ℝ × M =>
        tensor04StandardAt (I := I) (S.base.rm04 q.1 q.2) (e a q) (e b q) (e c q) (e d q))
        (Icc 0 T ×ˢ U) := by
      apply hA.eval_continuousOn (τ := Prod.fst) (b := Prod.snd)
        (v := fun k q => vec4 (e a q) (e b q) (e c q) (e d q) k)
        continuous_fst.continuousOn (fun _ hq => hq.1) continuous_snd.continuousOn
      intro k
      fin_cases k <;> first | exact he a | exact he b | exact he c | exact he d
    exact continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j =>
      hentry (bivectorIndex3 i).1 (bivectorIndex3 i).2 (bivectorIndex3 j).2 (bivectorIndex3 j).1
  intro t x hx
  let gτ := S.base.metric t
  let v := fun i => e i (t, x)
  have horth_e (a b : Fin 3) : gτ.inner x (v a) (v b) = if a = b then 1 else 0 := by
    have hb := smoothOrthoOpen_subset_baseSet (I := I) (M := M) α hx
    simpa only [idx.injective.eq_iff] using chartFrameNorm_orthonormal gτ α hb (idx a) (idx b)
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hpair : gτ.inner x (∑ j, c j • v j) (v i) = 0 := by rw [hc]; simp
    rw [map_sum, sum_apply] at hpair
    rw [Finset.sum_eq_single i] at hpair
    · rw [ContinuousLinearMap.map_smul, smul_apply,
        horth_e i i, ite_eq_left rfl, smul_eq_mul, mul_one] at hpair
      exact hpair
    · intro j _ hji
      rw [ContinuousLinearMap.map_smul, smul_apply,
        horth_e j i, ite_eq_right hji, smul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hsp : Submodule.span ℝ (Set.range v) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by simp only [Fintype.card_fin, hdim x])
  let basis : Module.Basis (Fin 3) ℝ (TangentSpace I x) := Module.Basis.mk hli hsp.symm.le
  have hbasis : (basis : Fin 3 → TangentSpace I x) = v := by
    funext a
    exact Module.Basis.mk_apply hli hsp.symm.le a
  have horth : OrthonormalBasisAt (I := I) gτ x basis := by
    intro i j
    rw [hbasis]
    exact horth_e i j
  refine ⟨basis, horth, ?_⟩
  ext i j
  simp only [curvatureOperatorMatrixAt, hbasis]
  rfl

/-- Test continuity of an intrinsic quantity on the flow using its formula in
an arbitrary orthonormal frame. No global choice of continuous frames is needed. -/
theorem continuousOn_of_curvatureOperatorMatrixAt
    {B : Type*} [TopologicalSpace B]
    {T : ℝ} (hT : 0 < T)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    (hS : IsSolutionOn (I := I) S)
    (hdim : ∀ x : M, Module.finrank ℝ (TangentSpace I x) = 3)
    {F : ℝ × M → B} (φ : ℝ → Matrix (Fin 3) (Fin 3) ℝ → B)
    (hφ : ContinuousOn (fun p : ℝ × Matrix (Fin 3) (Fin 3) ℝ => φ p.1 p.2)
      (Icc 0 T ×ˢ univ))
    (hF : ∀ (t : ℝ), t ∈ Icc 0 T → ∀ (x : M) (basis : Module.Basis (Fin 3) ℝ (TangentSpace I x)),
      OrthonormalBasisAt (I := I) (S.base.metric t) x basis →
      F (t, x) = φ t (curvatureOperatorMatrixAt (I := I) x basis
        (metricAlgebraicCurvatureTensorAt (S.base.metric t) x))) :
    ContinuousOn F (Icc 0 T ×ˢ univ) := by
  apply continuousOn_of_locally_continuousOn
  intro q _
  obtain ⟨U, hU, hq, m, hm, hbasis⟩ :=
    exists_local_continuous_curvatureOperatorMatrixAt hT S hS hdim q.2
  refine ⟨univ ×ˢ U, isOpen_univ.prod hU, ⟨mem_univ _, hq⟩, ?_⟩
  simp only [prod_inter_prod, inter_univ, univ_inter]
  refine (hφ.comp' (continuous_fst.continuousOn.prodMk hm) (fun _ hp => ⟨hp.1, trivial⟩)).congr ?_
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  obtain ⟨b, hb, he⟩ := hbasis t x hx
  exact (hF t ht x b hb).trans (congrArg (φ t) he.symm)

theorem tensor04FiberNorm_rm04_continuousOn
    {T : ℝ} (hT : 0 < T)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    (hS : IsSolutionOn (I := I) S)
    (hdim : ∀ x : M, Module.finrank ℝ (TangentSpace I x) = 3) :
    ContinuousOn (fun q : ℝ × M =>
        tensor04FiberNorm (S.base.metric q.1) q.2 (S.base.rm04 q.1 q.2))
      (Set.Icc 0 T ×ˢ (Set.univ : Set M)) := by
  refine continuousOn_of_curvatureOperatorMatrixAt hT S hS hdim
    (fun _ A => Real.sqrt (4 * ‖Matrix.frobeniusEuclidean A‖ ^ 2))
    (continuousOn_const.mul ((Matrix.frobeniusEuclidean.continuous.comp
      continuous_snd).continuousOn.norm.pow 2)).sqrt ?_
  intro t _ x basis horth
  let A := metricAlgebraicCurvatureTensorAt (S.base.metric t) x
  have h := inner0S_algebraic_eq_four_mul_matrixInner (S.base.metric t) x basis horth A A
  rw [real_inner_self_eq_norm_sq] at h
  exact congrArg Real.sqrt h

theorem continuousOn_leastCurvatureOperatorEigenvalueAt_rm04
    {T : ℝ} (hT : 0 < T)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    (hS : IsSolutionOn (I := I) S)
    (hdim : ∀ x : M, Module.finrank ℝ (TangentSpace I x) = 3) :
    ContinuousOn (fun q : ℝ × M =>
      leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric q.1) q.2
        ⟨S.base.rm04 q.1 q.2,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := I) (S.base.metric q.1) q.2⟩)
      (Set.Icc 0 T ×ˢ (Set.univ : Set M)) := by
  let L : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp Matrix.toEuclideanLin.toLinearMap
  refine continuousOn_of_curvatureOperatorMatrixAt hT S hS hdim
    (fun _ A => (L A).rayleighInf)
    (ContinuousLinearMap.continuous_rayleighInf.comp
      (L.continuous_of_finiteDimensional.comp continuous_snd)).continuousOn ?_
  intro t _ x basis horth
  let gτ := S.base.metric t
  let A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x :=
    ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) gτ x⟩
  change leastCurvatureOperatorEigenvalueAt (I := I) gτ x A = _
  rw [leastCurvatureOperatorEigenvalueAt_eq_sectionalMin gτ x basis horth A]
  let B := (Matrix.toEuclideanLin (curvatureOperatorMatrixAt (I := I) x basis
    A)).toContinuousLinearMap
  have hsym : B.toLinearMap.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (curvatureOperatorMatrixAt_isHermitian (I := I) x basis A)
  have hmin := hsym.rayleighInf_eq_last
    (N := 2) (by simp only [finrank_euclideanSpace, Fintype.card_fin])
  exact hmin.symm

theorem continuousOn_leastCurvatureOperatorEigenvalueAt_rm04_time
    {T : ℝ} (hT : 0 < T)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    (hS : IsSolutionOn (I := I) S)
    (hdim : ∀ x : M, Module.finrank ℝ (TangentSpace I x) = 3) (x : M) :
    ContinuousOn (fun t : ℝ => leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t) x
      ⟨S.base.rm04 t x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) (S.base.metric t) x⟩)
      (Set.Icc 0 T) := by
  have hf : Continuous (fun t : ℝ => (t, x)) := continuous_id.prodMk continuous_const
  have hm : MapsTo (fun t : ℝ => (t, x)) (Icc 0 T) (Icc 0 T ×ˢ univ) :=
    fun _ ht => ⟨ht, trivial⟩
  have hc := (continuousOn_leastCurvatureOperatorEigenvalueAt_rm04 hT S hS hdim).comp'
    hf.continuousOn hm
  exact hc

theorem curvatureOperatorImageAt_finrank_le_at_terminal
    {T : ℝ} (hT : 0 < T)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    (hS : IsSolutionOn S)
    (hdim : ∀ x : M, Module.finrank ℝ (TangentSpace I x) = 3)
    (x : M) {q : ℕ}
    (hbound : ∀ t ∈ Ioo 0 T,
      Module.finrank ℝ (curvatureOperatorImageAt (S.base.metric t) x
        (metricAlgebraicCurvatureTensorAt (S.base.metric t) x)) ≤ q) :
    Module.finrank ℝ (curvatureOperatorImageAt (S.base.metric T) x
      (metricAlgebraicCurvatureTensorAt (S.base.metric T) x)) ≤ q := by
  obtain ⟨U, _, hx, m, hm, hbasis⟩ :=
    exists_local_continuous_curvatureOperatorMatrixAt hT S hS hdim x
  let L : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp Matrix.toEuclideanLin.toLinearMap
  let A := fun t : ℝ => L (m (t, x))
  have hcont : ContinuousOn A (Icc 0 T) :=
    L.continuous_of_finiteDimensional.comp_continuousOn (hm.comp'
      (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht, hx⟩))
  have hrank (t : ℝ) : Module.finrank ℝ (A t).range =
      Module.finrank ℝ (curvatureOperatorImageAt (S.base.metric t) x
        (metricAlgebraicCurvatureTensorAt (S.base.metric t) x)) := by
    obtain ⟨basis, horth, heq⟩ := hbasis t x hx
    change Module.finrank ℝ
      (Matrix.toEuclideanLin (m (t, x))).range = _
    have hmatrixRank (B : Matrix (Fin 3) (Fin 3) ℝ) :
        B.rank = Module.finrank ℝ B.toEuclideanLin.range :=
      Matrix.rank_eq_finrank_range_toLin B
        (PiLp.basisFun 2 ℝ (Fin 3)) (PiLp.basisFun 2 ℝ (Fin 3))
    rw [← hmatrixRank, heq]
    rw [← metricCurvatureOperatorRankAt_eq_matrix_rank_of_orthonormal
      (S.base.metric t) x (hdim x) basis horth]
    exact metricCurvatureOperatorRankAt_eq_curvatureOperatorImageAt_finrank
      (S.base.metric t) x (hdim x)
  have hend : ContinuousWithinAt A (Iio T) T := by
    have h := hcont T ⟨hT.le, le_rfl⟩
    rw [ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsLE hT] at h
    exact h.mono_left (nhdsWithin_mono T Iio_subset_Iic_self)
  have hev := hend.eventually_finrank_range_ge
  obtain ⟨t, ht, hle⟩ := (Filter.eventually_and.2 ⟨Ioo_mem_nhdsLT hT, hev⟩).exists
  rw [hrank T, hrank t] at hle
  exact hle.trans (hbound t ht)

end DifferentialGeometry.PDE.RicciFlow
