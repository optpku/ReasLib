/-
Source: https://github.com/openai/math
-/

/- Adapted from openai/math, lean/OAI/MathematicalPhysics/RapidForcing/RationalProfiles.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
import ReasLib.Analysis.Real.RatBall.Exp
import ReasLib.Analysis.FluidMechanics.NavierStokes.Support.MathematicalPhysics.RapidForcing.EffectiveProfiles

namespace OAI

section

open scoped BigOperators Topology
open Filter
namespace RapidForcing.EffectiveProfile

def glueBall : GluePoly → ℚ → ℕ → RatBall
  | [], _, _ => RatBall.point 0
  | (a, n) :: p, q, k => ((RatBall.point a).mul (RatBall.invPowMul n q k)).add (glueBall p q k)

lemma glueBall_approximates (p : GluePoly) (q : ℚ) : RatBall.Approximates (glueBall p q) (glue p q) := by
  induction p with
  | nil => simpa [glueBall, glue] using RatBall.approximates_point 0
  | cons a p ih =>
    rcases a with ⟨a, n⟩
    exact ((RatBall.approximates_point a).mul (RatBall.invPowMul_approximates n q)).add ih

def Expr.numeric : Expr → ℚ → ℕ → RatBall
  | .const a, _, _ => RatBall.point a
  | .left p, q, k => glueBall p q k
  | .right p, q, k => glueBall p (1 - q) k
  | .invDen n, q, k => (RatBall.invDenom q k).pow n
  | .add a b, q, k => (a.numeric q k).add (b.numeric q k)
  | .mul a b, q, k => (a.numeric q k).mul (b.numeric q k)

lemma Expr.numeric_approximates (e : Expr) (q : ℚ) : RatBall.Approximates (e.numeric q) (e.value q) := by
  induction e with
  | const a => exact RatBall.approximates_point a
  | left p => exact glueBall_approximates p q
  | right p => simpa [Expr.value, Expr.numeric] using glueBall_approximates p (1 - q)
  | invDen n => exact (RatBall.invDenom_approximates q).pow n
  | add a b ha hb => exact ha.add hb
  | mul a b ha hb => exact ha.mul hb

def Expr.numericError (e : Expr) (q : ℚ) (k : ℕ) (inputError : ℚ) : ℚ :=
  (e.numeric q k).radius + e.diff.bound * inputError

lemma Expr.numeric_error_le (e : Expr) (q : ℚ) (k : ℕ) (r : ℚ) (x : ℝ)
    (hx : |(q : ℝ) - x| ≤ (r : ℝ)) :
    |((e.numeric q k).center : ℝ) - e.value x| ≤ (e.numericError q k r : ℝ) := by
  have he := ((e.numeric_approximates q).contains k).abs_center_sub
  have hd : |e.value q - e.value x| ≤ (e.diff.bound : ℝ) * |(q : ℝ) - x| := by
    exact e.lipschitz.dist_le_mul (q : ℝ) x
  calc
    _ ≤ |((e.numeric q k).center : ℝ) - e.value q| + |e.value q - e.value x| := abs_sub_le _ _ _
    _ ≤ (e.numeric q k).radius + (e.diff.bound : ℝ) * (r : ℝ) :=
      add_le_add he (hd.trans (mul_le_mul_of_nonneg_left hx (by exact_mod_cast e.diff.bound_nonneg)))
    _ = _ := by simp [numericError]

end RapidForcing.EffectiveProfile

end

end OAI
