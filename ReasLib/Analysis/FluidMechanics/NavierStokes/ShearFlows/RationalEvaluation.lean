/-
Source: https://github.com/openai/math
-/

/- Adapted from openai/math, lean/OAI/MathematicalPhysics/NavierStokes/ShearFlows/RationalEvaluation.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
import ReasLib.Analysis.Real.RatBall.Exp
import ReasLib.Analysis.FluidMechanics.NavierStokes.ShearFlows.EffectiveProfiles

namespace OAI

noncomputable section
namespace ShearFlows
namespace ProfileExpr

def enclose : ProfileExpr → ℚ → ℕ → RatBall
  | .const r, _, _ => .point r
  | .coord, q, _ => .point q
  | .glue k a b, q, n => RatBall.invPowMul k (a*q+b) n
  | .denom k a b, q, n => (RatBall.invDenom (a*q+b) n).pow k
  | .add f g, q, n => (f.enclose q n).add (g.enclose q n)
  | .mul f g, q, n => (f.enclose q n).mul (g.enclose q n)

theorem enclose_approximates (e : ProfileExpr) (q : ℚ) :
    RatBall.Approximates (e.enclose q) (e.val q) := by
  induction e with
  | const r => exact RatBall.approximates_point r
  | coord => exact RatBall.approximates_point q
  | glue k a b =>
    simpa [enclose, val, expNegInvGlue.invDenomPow] using RatBall.invPowMul_approximates k (a*q+b)
  | denom k a b =>
    simpa [enclose, val, expNegInvGlue.invDenomPow] using (RatBall.invDenom_approximates (a*q+b)).pow k
  | add f g hf hg => exact hf.add hg
  | mul f g hf hg => exact hf.mul hg

end ProfileExpr
end ShearFlows

end

end OAI
