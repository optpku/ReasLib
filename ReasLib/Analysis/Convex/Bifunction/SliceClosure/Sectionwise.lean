/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.SliceClosure
public import ReasLib.Topology.Semicontinuity.BallEnvelope.FixedPoint

/-!
# Semicontinuous sections and partial closure

Upper semicontinuity of every first-coordinate section makes the kernel a
fixed point of the first concave closure. Lower semicontinuity of every
second-coordinate section gives the corresponding fixed point of the second
convex closure. These identities apply the scalar ball-envelope fixed-point
lemmas section by section.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 33.
-/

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
