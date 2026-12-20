/-
Source: https://github.com/openai/math
-/

/- Adapted from openai/math, lean/OAI/MathematicalPhysics/NavierStokes/VelocityDetection/TailSpaceRestrictRestrict.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
import ReasLib.Analysis.FluidMechanics.NavierStokes.VelocityDetection.TailSpaceIntegrableKernelValue
import ReasLib.MeasureTheory.Integral.LinearCombination
import ReasLib.Analysis.FluidMechanics.NavierStokes.HeatTimeChange
import ReasLib.MeasureTheory.Integral.Parametric
import ReasLib.Analysis.FluidMechanics.NavierStokes.JetEvolution

namespace OAI

noncomputable section
namespace VelocityDetection.TailSpace.Jets
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open HeatKernels SpatialCalculus

@[simp] theorem restrict_restrict {n a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (J : compatibleJets n c) : restrict hab (restrict hbc J) = restrict (hab.trans hbc) J := by
  apply value_injective
  rfl

@[simp] theorem restrict_differentiate {n a b : ℕ} (hab : a ≤ b) (i : Fin n)
    (J : compatibleJets n (b + 1)) :
    restrict hab (differentiate i J) =
      differentiate i (restrict (Nat.add_le_add_right hab 1) J) := by
  apply value_injective
  simp only [restrict_value, value_differentiate]

theorem heatGradient_restrict {a : ℕ} {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (i : Fin 2) (J : compatibleJets 2 (a + 1)) :
    heatGradient ν t i (restrict (Nat.le_succ a) J) = heat ν t (differentiate i J) := by
  have hr : Real.sqrt (2 * ν * t) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  change -(Real.sqrt (2 * ν * t))⁻¹ • average (momentKernel i)
    (-Real.sqrt (2 * ν * t)) (restrict (Nat.le_succ a) J) = _
  rw [moment_average_eq, smul_smul]
  simp only [neg_mul_neg, inv_mul_cancel₀ hr, one_smul]
  rfl

private theorem normal_translate_directional {a : ℕ} (J : compatibleJets 2 (a + 1))
    (s : ℝ) (Y : Coord 2) :
    normal 2 Y • translate (s • Y) (directional Y J) =
      ∑ i : Fin 2, momentKernel i Y • translate (s • Y) (differentiate i J) :=
  by
    let L : compatibleJets 2 a →ₗᵢ[ℝ] compatibleJets 2 a := translateLI (s • Y)
    change normal 2 Y • L (∑ i : Fin 2, Y i • differentiate i J) =
      ∑ i : Fin 2, (Y i * normal 2 Y) • L (differentiate i J)
    simpa only [LinearIsometry.coe_toLinearMap] using
      ReasLib.smul_map_sum_smul L.toLinearMap (normal 2 Y)
        (fun i : Fin 2 => Y i) (fun i => differentiate i J)

private def normalAverageDerivative {a : ℕ} (J : compatibleJets 2 (a + 1))
    (r : ℝ) (Y : Coord 2) : compatibleJets 2 a :=
  ∑ i : Fin 2, momentKernel i Y • translate (r • Y) (differentiate i J)

private theorem normalAverageDerivative_integrable {a : ℕ}
    (J : compatibleJets 2 (a + 1)) (r : ℝ) : Integrable (normalAverageDerivative J r) :=
  MeasureTheory.integrable_fintype_sum (fun i =>
    integrable_average (integrable_momentKernel i) r (differentiate i J))

private theorem norm_normalAverageDerivative {a : ℕ} (J : compatibleJets 2 (a + 1))
    (Y : Coord 2) (r : ℝ) :
    ‖normalAverageDerivative J r Y‖ ≤ (∑ i : Fin 2, ‖momentKernel i Y‖) * ‖J‖ :=
  ReasLib.norm_sum_smul_le_sum_norm_mul (fun i => momentKernel i Y)
    (fun i => translate (r • Y) (differentiate i J))
    (fun i => by rw [norm_translate]; exact norm_differentiate_le i J)

private theorem hasDerivAt_normal_integrand {a : ℕ} (J : compatibleJets 2 (a + 1))
    (Y : Coord 2) (r : ℝ) :
    HasDerivAt (fun s => normal 2 Y • translate (s • Y) (restrict (Nat.le_succ a) J))
      (normalAverageDerivative J r Y) r := by
  have hd := (hasDerivAt_translate J Y r).const_smul (normal 2 Y)
  simp only [normal_translate_directional] at hd
  convert hd using 1
  rfl

theorem hasDerivAt_average_normal {a : ℕ} (J : compatibleJets 2 (a + 1)) (s : ℝ) :
    HasDerivAt (fun r => average (normal 2) r (restrict (Nat.le_succ a) J))
      (∑ i : Fin 2, average (momentKernel i) s (differentiate i J)) s :=
  by
    apply MeasureTheory.hasDerivAt_integral_sum_of_dominated
      (fun r Y => normal 2 Y • translate (r • Y) (restrict (Nat.le_succ a) J))
      (fun i r Y => momentKernel i Y • translate (r • Y) (differentiate i J)) s
      (bound := fun Y => (∑ i : Fin 2, ‖momentKernel i Y‖) * ‖J‖)
    · exact fun r => integrable_average (integrable_normal 2) r _
    · exact fun i => integrable_average (integrable_momentKernel i) s _
    · exact (MeasureTheory.integrable_fintype_sum (fun i : Fin 2 => (integrable_momentKernel i).norm)).mul_const ‖J‖
    · exact norm_normalAverageDerivative J
    · exact hasDerivAt_normal_integrand J

def laplaceJet {n a : ℕ} (J : compatibleJets n (a + 2)) : compatibleJets n a :=
  ∑ i : Fin n, differentiate i (differentiate i J)

def laplaceL (n a : ℕ) : compatibleJets n (a + 2) →L[ℝ] compatibleJets n a :=
  ∑ i : Fin n, (differentiateL i).comp (differentiateL i)

@[simp] theorem laplaceL_apply {n a : ℕ} (J : compatibleJets n (a + 2)) :
    laplaceL n a J = laplaceJet J := by simp [laplaceL, laplaceJet, differentiateL]

theorem value_laplaceJet {n a : ℕ} (J : compatibleJets n (a + 2)) (X : Coord n) :
    value (laplaceJet J) X = ∑ i : Fin n, partialD i (partialD i (value J)) X := by
  change evaluate X (∑ i : Fin n, differentiate i (differentiate i J)) = _
  rw [map_sum]
  simp only [evaluate_apply, value_differentiate]

theorem hasDerivAt_average_normal_laplace {a : ℕ}
    (J : compatibleJets 2 (a + 2)) (s : ℝ) :
    HasDerivAt (fun r => average (normal 2) r (restrict (by omega : a ≤ a + 2) J))
      (s • average (normal 2) s (laplaceJet J)) s := by
  have hh := hasDerivAt_average_normal (restrict (Nat.le_succ (a + 1)) J) s
  simp only [restrict_restrict] at hh
  have hi (i : Fin 2) : average (momentKernel i) s
      (differentiate i (restrict (Nat.le_succ (a + 1)) J)) =
      s • average (normal 2) s (differentiate i (differentiate i J)) := by
    rw [← restrict_differentiate (Nat.le_succ a) i J, moment_average_eq]
  simp only [hi] at hh
  have he : (∑ i : Fin 2, s • average (normal 2) s (differentiate i (differentiate i J))) =
      s • average (normal 2) s (laplaceJet J) := by
    change (∑ i : Fin 2, s • averageL (integrable_normal 2) s
      (differentiate i (differentiate i J))) = s • averageL (integrable_normal 2) s _
    rw [laplaceJet, map_sum, Finset.smul_sum]
  simpa only [he] using hh

theorem hasDerivAt_heat {a : ℕ} {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (J : compatibleJets 2 (a + 2)) :
    HasDerivAt (fun r => heat ν r (restrict (by omega : a ≤ a + 2) J))
      (ν • heat ν t (laplaceJet J)) t :=
  ReasLib.hasDerivAt_heatTimeChange (hasDerivAt_average_normal_laplace J) hν ht

theorem hasDerivWithinAt_heat_zero {a : ℕ} {ν : ℝ} (hν : 0 < ν)
    (J : compatibleJets 2 (a + 2)) :
    HasDerivWithinAt (fun r => heat ν r (restrict (by omega : a ≤ a + 2) J))
      (ν • laplaceJet J) (Ici (0 : ℝ)) 0 :=
  by
    simpa only [heat_zero] using
      (ReasLib.hasDerivWithinAt_zero_of_continuous_derivative
        (d := fun t => ν • heat ν t (laplaceJet J))
        (continuous_heat ν (restrict (by omega : a ≤ a + 2) J)).continuousWithinAt
        ((continuous_heat ν (laplaceJet J)).const_smul ν).continuousWithinAt
        (fun _ ht => hasDerivAt_heat hν ht J))

end VelocityDetection.TailSpace.Jets
end

end OAI
