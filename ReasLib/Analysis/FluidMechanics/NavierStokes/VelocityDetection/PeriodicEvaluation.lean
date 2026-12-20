/-
Source: https://github.com/openai/math
-/

/- Adapted from openai/math, lean/OAI/MathematicalPhysics/NavierStokes/VelocityDetection/PeriodicEvaluation.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
import ReasLib.Analysis.FluidMechanics.NavierStokes.VelocityDetection.PeriodicMild
import ReasLib.Analysis.FluidMechanics.NavierStokes.VelocityDetection.PeriodicSpaceOfPeriodicCurve
import ReasLib.Analysis.Calculus.ContDiff.JetEvaluation

namespace OAI

noncomputable section
namespace VelocityDetection.PeriodicSpace.Jets
open Set Function Filter MeasureTheory
open scoped Topology ContDiff ZeroAtInfty BigOperators
open PeriodicMild

theorem continuous_uncurry_value {a : ℕ} {J : ℝ → compatibleJets 2 a}
    (hJ : Continuous J) : Continuous (fun p : ℝ × Coord 2 => value (J p.1) p.2) := by
  let L : compatibleJets 2 a →L[ℝ] PeriodicSpace.compatible 2 :=
    LinearMap.mkContinuous
      { toFun := fun J : compatibleJets 2 a => entry J 0 (Nat.zero_le a) Fin.elim0
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
      1 (fun J => by
        change ‖entry J 0 (Nat.zero_le a) Fin.elim0‖ ≤ 1 * ‖J‖
        rw [one_mul]; exact norm_entry_le _ _ _ _)
  have hb : Continuous (fun t : ℝ => PeriodicSpace.realLift (L (J t))) :=
    PeriodicSpace.realLiftLI.continuous.comp (L.continuous.comp hJ)
  exact (hb.comp continuous_fst).eval continuous_snd

theorem hasDerivAt_value_curve {a : ℕ} {J : ℝ → compatibleJets 2 a}
    {J' : compatibleJets 2 a} {t : ℝ} (hJ : HasDerivAt J J' t) (X : Coord 2) :
    HasDerivAt (fun r => value (J r) X) (value J' X) t :=
  (evaluate X).hasFDerivAt.comp_hasDerivAt t hJ

theorem contDiff_uncurry_value (a : ℕ) {J : ℝ → compatibleJets 2 a}
    (hJ : ContDiff ℝ a J) : ContDiff ℝ a (fun p : ℝ × Coord 2 => value (J p.1) p.2) :=
  ReasLib.contDiff_jetEvaluation (E := fun k => ↥(compatibleJets 2 k)) (fun _ => evaluate) (fun a => restrictL (Nat.le_succ a)) (fun _ => differentiateL) (fun h => continuous_uncurry_value h) (fun _ _ _ => rfl) (fun _ => hasFDerivAt_value) a hJ

end VelocityDetection.PeriodicSpace.Jets
end

end OAI
