/-
Source: https://github.com/openai/math
-/

/- Adapted from openai/math, lean/OAI/MathematicalPhysics/NavierStokes/ForcedComputation/Programs/ClockedRationalEvaluation.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
import ReasLib.Analysis.FluidMechanics.NavierStokes.ForcedComputation.Programs.ClockedFieldBalls

namespace OAI

/-! Finite rational evaluation of a clocked expression, with an adaptive
search justified by convergence of its explicit rational enclosures. -/

namespace ForcedComputation.ClockedExpr
open ShearFlows Filter
open scoped Topology

noncomputable def enclose : (e : ClockedExpr) → e.Valid → RationalSpaceTime → ℕ → RatBall
  | .const r, _, _, _ => .point r
  | .profile q, _, y, n => q.enclose y.1 n
  | .field q e, he, y, n => fieldBall q e he y n
  | .add e f, he, y, n => (e.enclose he.1 y n).add (f.enclose he.2 y n)
  | .mul e f, he, y, n => (e.enclose he.1 y n).mul (f.enclose he.2 y n)

theorem enclose_approximates {e : ClockedExpr} (he : e.Valid) (y : RationalSpaceTime) :
    RatBall.Approximates (e.enclose he y) (e.val (rationalPoint y)) := by
  induction e with
  | const r => exact RatBall.approximates_point r
  | profile q => exact q.enclose_approximates y.1
  | field q e => exact fieldBall_approximates q he y
  | add e f ih₁ ih₂ => exact (ih₁ he.1).add (ih₂ he.2)
  | mul e f ih₁ ih₂ => exact (ih₁ he.1).mul (ih₂ he.2)

noncomputable def evaluateRational (e : ClockedExpr) (he : e.Valid)
    (y : RationalSpaceTime) (ε : ℚ) (hε : 0 < ε) : ℚ :=
  (e.enclose_approximates he y).evaluate ε hε

theorem evaluateRational_spec {e : ClockedExpr} (he : e.Valid)
    (y : RationalSpaceTime) (ε : ℚ) (hε : 0 < ε) :
    |e.val (rationalPoint y) - (e.evaluateRational he y ε hε : ℝ)| ≤ (ε : ℝ) :=
  (e.enclose_approximates he y).evaluate_spec ε hε

end ForcedComputation.ClockedExpr

end OAI
