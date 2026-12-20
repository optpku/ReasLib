/-
Source: https://github.com/openai/math
-/

/- Adapted from openai/math, lean/OAI/MathematicalPhysics/NavierStokes/ForcedComputation/Programs/NonperiodicRationalEvaluation.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
import ReasLib.Analysis.FluidMechanics.NavierStokes.ForcedComputation.Programs.NonperiodicAtoms

namespace OAI

/-! A terminating rational evaluation procedure for every finite moving
gate expression and all of its formal mixed derivatives. -/

noncomputable section
namespace ForcedComputation.NonperiodicExpr
open ShearFlows Filter
open scoped Topology

def enclose : NonperiodicExpr → RationalSpaceTime → ℕ → RatBall
  | .const r, _, _ => .point r
  | .coord j, y, _ => .point (rationalCoord j y)
  | .atom a e, y, n => a.enclose (e.enclose y n) n
  | .add e f, y, n => (e.enclose y n).add (f.enclose y n)
  | .mul e f, y, n => (e.enclose y n).mul (f.enclose y n)

theorem enclose_approximates (e : NonperiodicExpr) (y : RationalSpaceTime) :
    RatBall.Approximates (e.enclose y) (e.val (rationalPoint y)) := by
  induction e with
  | const r => exact RatBall.approximates_point r
  | coord j => simpa only [val, enclose, timeSpaceCoord_rational] using
      RatBall.approximates_point (rationalCoord j y)
  | atom a e ih => exact a.enclose_approximates ih
  | add e f ihe ihf => exact ihe.add ihf
  | mul e f ihe ihf => exact ihe.mul ihf

def evaluateRational (e : NonperiodicExpr) (y : RationalSpaceTime) (ε : ℚ) (hε : 0 < ε) : ℚ :=
  (e.enclose_approximates y).evaluate ε hε

theorem evaluateRational_spec (e : NonperiodicExpr) (y : RationalSpaceTime)
    (ε : ℚ) (hε : 0 < ε) :
    |e.val (rationalPoint y) - (e.evaluateRational y ε hε : ℝ)| ≤ (ε : ℝ) :=
  (e.enclose_approximates y).evaluate_spec ε hε

end ForcedComputation.NonperiodicExpr

end

end OAI
