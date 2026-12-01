/- Adapted from openai/math, lean/OAI/MathematicalPhysics/NavierStokes/VelocityDetection/HeatKernelsIntegrableOnInvSqrt.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
import Mathlib
import Batteries.Tactic.Alias
import ReasLib.MeasureTheory.Integral.InvSqrt

noncomputable section
namespace OAI.VelocityDetection.HeatKernels
alias integrableOn_inv_sqrt := _root_.ReasLib.MeasureTheory.integrableOn_inv_sqrt
alias integral_inv_sqrt := _root_.ReasLib.MeasureTheory.integral_inv_sqrt
end OAI.VelocityDetection.HeatKernels
end
