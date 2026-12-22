/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Analysis.InnerProductSpace.Chord
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Sphere.Round.Intrinsic
import ReasLib.Geometry.DifferentialGeometry.Geometry.Exponential.MinimizingGeodesic
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling
import ReasLib.Geometry.DifferentialGeometry.Geometry.Comparison.BonnetMyers.Diameter
import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.Sphere.ConstCurvature
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Analysis.Normed.Module.Connected

/-! # Intrinsic distance and chord length on a round sphere -/

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Metric Module
open scoped Manifold ContDiff _root_.Topology ENNReal RealInnerProductSpace

namespace DifferentialGeometry.Geometry

open Riemannian Riemannian.Exponential Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {n : ℕ} [Fact (finrank ℝ E = n + 1)] [NeZero n]

local notation "S" => sphere (0 : E) 1

private instance sphereModel_neZero :
    NeZero (finrank ℝ (EuclideanSpace ℝ (Fin n))) := by
  simpa using (inferInstance : NeZero n)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

omit [FiniteDimensional ℝ E] in
private theorem connected_round_sphere (n : ℕ) [Fact (finrank ℝ E = n + 1)] [NeZero n] :
    ConnectedSpace (sphere (0 : E) 1) := by
  apply Subtype.connectedSpace
  apply isConnected_sphere
  · apply Module.one_lt_rank_of_one_lt_finrank
    rw [Fact.out (p := finrank ℝ E = n + 1)]
    have := NeZero.pos n
    omega
  · norm_num

/-- A minimizing exponential and the explicit great-circle equation identify
the cosine of intrinsic distance, including antipodal pairs. -/
theorem cos_riemannianEDistOf_roundMetric (n : ℕ) [Fact (finrank ℝ E = n + 1)] [NeZero n]
    (p q : S) :
    Real.cos (riemannianEDistOf (roundMetric (E := E) (n := n)) p q).toReal =
      ⟪(p : E), (q : E)⟫ := by
  let g := roundMetric (E := E) (n := n)
  let _ : IsManifold (𝓡 n) 1 S := IsManifold.of_le (n := ∞) (by decide)
  let _ : TopologicalSpace.MetrizableSpace S :=
    Manifold.metrizableSpace (𝓡 n) S
  let _ : T3Space S := inferInstance
  let _ : RiemannianBundle (fun q : S => TangentSpace (𝓡 n) q) :=
    ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun q : S => TangentSpace (𝓡 n) q) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro q v w; rfl⟩⟩
  let _ : EMetricSpace S := EMetricSpace.ofRiemannianMetric (𝓡 n) S
  let _ : PseudoEMetricSpace S :=
    (EMetricSpace.ofRiemannianMetric (𝓡 n) S).toPseudoEMetricSpace
  let _ : @CompleteSpace S
      (@PseudoEMetricSpace.toUniformSpace _ ‹PseudoEMetricSpace S›) :=
    (RiemannianMetricComplete.of_compact g).complete
  let _ : ConnectedSpace S := connected_round_sphere n
  have hEnorm : IsMetricNorm (I := 𝓡 n) g :=
    fun q v => tensor0SBundle_enorm_eq_riemannianBundle_enorm g q v
  have hpp : ⟪(p : E), (p : E)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere p, one_pow]
  rw [riemannianEDistOf_eq_riemannianEDist g hEnorm]
  by_cases hpne : p = q
  · subst q
    rw [Manifold.riemannianEDist_self, ENNReal.toReal_zero, Real.cos_zero, hpp]
  have hfin : riemannianEDist (𝓡 n) p q ≠ ⊤ := riemannianEDist_ne_top p q
  have hdne : riemannianEDist (𝓡 n) p q ≠ 0 :=
    fun hzero => hpne (riemannianEDist_eq_zero_imp_eq p q hzero)
  let r : ℝ := (riemannianEDist (𝓡 n) p q).toReal
  have hrpos : 0 < r := ENNReal.toReal_pos hdne hfin
  obtain ⟨v, hvexp, hvnorm⟩ := minExp_of_ne_top g hEnorm p q hfin
  have hinner_v : g.inner p v v = r ^ 2 := by
    rw [← Real.sq_sqrt (metric_inner_self_nonneg g p v), hvnorm]
  let w : TangentSpace (𝓡 n) p := r⁻¹ • v
  have hinner_w : g.inner p w w = 1 := by
    dsimp only [w]
    rw [SmoothRiemannianMetric.metric_inner_smul_self, hinner_v, ← mul_pow, inv_mul_cancel₀ hrpos.ne', one_pow]
  have hw : ‖dIncl (n := n) p w‖ = 1 := by
    have hsq : ‖dIncl (n := n) p w‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, ← roundMetric_inner]
      exact hinner_w
    nlinarith [norm_nonneg (dIncl (n := n) p w)]
  have hsmul : r • w = v := by
    dsimp only [w]
    rw [smul_smul, mul_inv_cancel₀ hrpos.ne', one_smul]
  have hval := round_exp_val hEnorm p w hw r
  rw [hsmul, hvexp] at hval
  have hdot := congrArg
    (fun q : E => ⟪(p : E), q⟫) hval
  change ⟪(p : E), (q : E)⟫ =
    ⟪(p : E), Real.cos r • (p : E) + Real.sin r • dIncl (n := n) p w⟫ at hdot
  simp only [inner_add_right, real_inner_smul_right, hpp, dIncl_orth, mul_one,
    mul_zero, add_zero] at hdot
  exact hdot.symm

/-- The diameter estimate gives the branch of the inverse cosine. -/
theorem riemannianEDistOf_roundMetric_le_pi (hn : 2 ≤ n) (p q : S) :
    riemannianEDistOf (roundMetric (E := E) (n := n)) p q ≤ ENNReal.ofReal Real.pi := by
  let _ : ConnectedSpace S := connected_round_sphere n
  let g := roundMetric (E := E) (n := n)
  have hRic := ricciBound_of_sec g 1 (fun z v w => by
    simpa only [one_mul] using roundMetric_sec_value (E := E) (n := n) z v w)
  simpa only [Real.sqrt_one, div_one] using!
    BonnetMyers.bonnet_myers_pairwise_edist_le_of_complete_metric g
      (RiemannianMetricComplete.of_compact g) (by simpa using hn) zero_lt_one hRic p q

/-- Intrinsic distance in the round metric is the angle of the unit vectors. -/
theorem riemannianEDistOf_roundMetric_eq_angle (hn : 2 ≤ n) (p q : S) :
    riemannianEDistOf (roundMetric (E := E) (n := n)) p q =
      ENNReal.ofReal (InnerProductGeometry.angle (p : E) (q : E)) := by
  have hle := riemannianEDistOf_roundMetric_le_pi hn p q
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal Real.pi_pos.le] at hr
  rw [InnerProductGeometry.angle, norm_eq_of_mem_sphere p, norm_eq_of_mem_sphere q,
    one_mul, div_one, ← cos_riemannianEDistOf_roundMetric n,
    Real.arccos_cos ENNReal.toReal_nonneg hr, ENNReal.ofReal_toReal
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)]

/-- Compare intrinsic and extrinsic distances with the sharp constant π/2. -/
theorem riemannianEDistOf_roundMetric_le_chord (hn : 2 ≤ n) (p q : S) :
    riemannianEDistOf (roundMetric (E := E) (n := n)) p q ≤
      ENNReal.ofReal (Real.pi / 2 * ‖(p : E) - (q : E)‖) := by
  rw [riemannianEDistOf_roundMetric_eq_angle hn]
  exact ENNReal.ofReal_le_ofReal (InnerProductGeometry.angle_le_pi_div_two_mul_norm_sub
    (norm_eq_of_mem_sphere p) (norm_eq_of_mem_sphere q))

theorem riemannianEDistOf_roundMetric_antipodal (hn : 2 ≤ n) (p : S) :
    riemannianEDistOf (roundMetric (E := E) (n := n)) p (-p) = ENNReal.ofReal Real.pi := by
  rw [riemannianEDistOf_roundMetric_eq_angle hn, show ((-p : S) : E) = -(p : E) from rfl,
    InnerProductGeometry.angle_self_neg_of_nonzero
    (norm_ne_zero_iff.mp ((norm_eq_of_mem_sphere p).trans_ne one_ne_zero))]

/-- Uniform path bound on every unit round sphere of dimension at least two. -/
theorem exists_roundMetric_path_length_lt (hn : 2 ≤ n) {B : ℝ} (hB : Real.pi < B)
    (p q : S) :
    ∃ γ : ℝ → S, γ 0 = p ∧ γ 1 = q ∧
      ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 γ (Icc (0 : ℝ) 1) ∧
      metricPathELength (roundMetric (E := E) (n := n)) γ 0 1 < ENNReal.ofReal B := by
  exact exists_lt_of_edistOf_lt _
    ((riemannianEDistOf_roundMetric_le_pi hn p q).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (Real.pi_pos.trans hB)).mpr hB))

end DifferentialGeometry.Geometry
