/-
Source: https://github.com/openai/math
-/

/- Adapted from openai/math, lean/OAI/MathematicalPhysics/NavierStokes/ForcedComputation/Detector/CylinderMeasure.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
import ReasLib.MeasureTheory.Measure.UnitInterval
import ReasLib.Analysis.FluidMechanics.NavierStokes.ShearFlows.Model
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Prod

namespace OAI

/-! The product of planar volume and one unit of vertical period. -/

noncomputable section
namespace ForcedComputation.VelocityDetector
open ShearFlows MeasureTheory Set

def cylinderMeasure : Measure (Plane × ℝ) :=
  (volume : Measure Plane).prod MeasureTheory.volumeUnitInterval

abbrev CylinderL2 := Lp ℝ 2 cylinderMeasure

def CylinderContinuousL2 (F : ℝ → Plane × ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∃ U : ℝ → CylinderL2, ContinuousOn U S ∧
    ∀ t ∈ S, (fun x => U t x) =ᵐ[cylinderMeasure] F t

def CylinderC1L2 (F G : ℝ → Plane × ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∃ U V : ℝ → CylinderL2, ContinuousOn U S ∧ ContinuousOn V S ∧
    ∀ t ∈ S, ((fun x => U t x) =ᵐ[cylinderMeasure] F t) ∧
      ((fun x => V t x) =ᵐ[cylinderMeasure] G t) ∧ HasDerivWithinAt U (V t) S t

end ForcedComputation.VelocityDetector

end

end OAI
