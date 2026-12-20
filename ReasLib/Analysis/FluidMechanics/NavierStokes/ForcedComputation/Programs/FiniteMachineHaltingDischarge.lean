/-
Source: https://github.com/openai/math
-/

/- Adapted from openai/math, lean/OAI/MathematicalPhysics/NavierStokes/ForcedComputation/Programs/FiniteMachineHaltingDischarge.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
import ReasLib.Analysis.FluidMechanics.NavierStokes.ForcedComputation.Programs.FixedInterpreter
import ReasLib.Analysis.FluidMechanics.NavierStokes.ForcedComputation.Programs.MachineDecisionInput

namespace OAI

/-! Discharge of the finite-table undecidability input, using the fixed
universal interpreter and Mathlib's proved halting theorem. -/

namespace ForcedComputation

theorem finiteMachineHaltingUndecidable : FiniteMachineHaltingUndecidable := by
  rintro ⟨d, hd, hcorrect⟩
  obtain ⟨M, input, hi, hM⟩ := FiniteMachine.exists_fixed_universal_machine
  apply ComputablePred.halting_problem 0
  apply ComputablePred.computable_iff.mpr
  refine ⟨fun c : Nat.Partrec.Code => d (M, input (Encodable.encode c)),
    hd.comp ((Computable.const M).pair (hi.comp Computable.encode)), ?_⟩
  funext c
  apply propext
  have h := (hcorrect (M, input (Encodable.encode c)) (hM _).1).trans (hM _).2
  simpa only [Denumerable.ofNat_encode] using h.symm

end ForcedComputation

end OAI
