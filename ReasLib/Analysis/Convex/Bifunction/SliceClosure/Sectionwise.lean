module

public import ReasLib.Analysis.Convex.Bifunction.SliceClosure
public import ReasLib.Topology.Semicontinuity.BallEnvelope.FixedPoint

@[expose] public section

namespace Bifunction

/-- The first concave closure fixes a kernel with upper semicontinuous columns. -/
theorem concaveClosureInFirst_eq_of_upperSemicontinuous
    {m n : ℕ} {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hUpper : ∀ v, UpperSemicontinuous (fun u ↦ K u v)) :
    concaveClosureInFirst K = K := by
  funext u v
  exact congrFun (ERealFunction.ballSupEnvelope_eq_self_of_upperSemicontinuous (hUpper v)) u

/-- The second convex closure fixes a kernel with lower semicontinuous rows. -/
theorem convexClosureInSecond_eq_of_lowerSemicontinuous
    {m n : ℕ} {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hLower : ∀ u, LowerSemicontinuous (K u)) :
    convexClosureInSecond K = K := by
  funext u v
  exact congrFun (ERealFunction.ballInfEnvelope_eq_self_of_lowerSemicontinuous (hLower u)) v

end Bifunction
