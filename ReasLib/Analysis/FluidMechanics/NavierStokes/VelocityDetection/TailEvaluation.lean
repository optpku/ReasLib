/-
Source: https://github.com/openai/math
-/

/- Adapted from openai/math, lean/OAI/MathematicalPhysics/NavierStokes/VelocityDetection/TailEvaluation.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
import ReasLib.Analysis.FluidMechanics.NavierStokes.VelocityDetection.MildScalarGlobalJetsClamp
import ReasLib.Analysis.Calculus.ContDiff.JetEvaluation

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
open MildScalar

theorem continuous_uncurry_value {a : ℕ} {J : ℝ → compatibleJets 2 a}
    (hJ : Continuous J) : Continuous (fun p : ℝ × Coord 2 => value (J p.1) p.2) := by
  have hc : Continuous (fun t : ℝ => (valueTailL a (J t)).val.1) :=
    (TailSpace.toC0 2).continuous.comp ((valueTailL a).continuous.comp hJ)
  have hb : Continuous (fun t : ℝ => (valueTailL a (J t)).val.1.toBCF) :=
    ZeroAtInftyContinuousMap.isometry_toBCF.continuous.comp hc
  exact (hb.comp continuous_fst).eval continuous_snd

theorem hasDerivAt_value_curve {a : ℕ} {J : ℝ → compatibleJets 2 a}
    {J' : compatibleJets 2 a} {t : ℝ} (hJ : HasDerivAt J J' t) (X : Coord 2) :
    HasDerivAt (fun r => value (J r) X) (value J' X) t :=
  (evaluate (n := 2) (a := a) X).hasFDerivAt.comp_hasDerivAt t hJ

theorem contDiff_uncurry_value (a : ℕ) {J : ℝ → compatibleJets 2 a}
    (hJ : ContDiff ℝ a J) : ContDiff ℝ a (fun p : ℝ × Coord 2 => value (J p.1) p.2) :=
  ReasLib.contDiff_jetEvaluation (E := fun k => ↥(compatibleJets 2 k)) (fun _ => evaluate) (fun a => restrictL (Nat.le_succ a)) (fun _ => differentiateL) (fun h => continuous_uncurry_value h) (fun _ _ _ => rfl) (fun _ => hasFDerivAt_value) a hJ

end VelocityDetection.TailSpace.Jets
end

end OAI
