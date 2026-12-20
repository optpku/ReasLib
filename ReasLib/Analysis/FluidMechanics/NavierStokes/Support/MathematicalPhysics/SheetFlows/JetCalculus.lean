/-
Source: https://github.com/openai/math
-/

/- Adapted from openai/math, lean/OAI/MathematicalPhysics/SheetFlows/JetCalculus.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
import Mathlib
import ReasLib.Analysis.FluidMechanics.NavierStokes.Support.MathematicalPhysics.SheetFlows.Model
import ReasLib.Analysis.SpecialFunctions.SmoothTransitionBounds

namespace OAI

/-! SheetFlows jet calculus. -/

noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators Topology Polynomial
namespace Solenoidal

def flatJet (p : ℚ[X]) (x : ℝ) : ℝ :=
  (p.map (Rat.castHom ℝ)).eval x⁻¹ * expNegInvGlue x

def flatNext (p : ℚ[X]) : ℚ[X] := Polynomial.X ^ 2 * (p - p.derivative)

theorem flatJet_smooth (p : ℚ[X]) : ContDiff ℝ (⊤ : ℕ∞) (flatJet p) :=
  expNegInvGlue.contDiff_polynomial_eval_inv_mul _

theorem flatJet_hasDerivAt (p : ℚ[X]) (x : ℝ) :
    HasDerivAt (flatJet p) (flatJet (flatNext p) x) x := by
  unfold flatJet
  simpa only [flatNext, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_sub, Polynomial.map_X, Polynomial.derivative_map] using
    expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (p.map (Rat.castHom ℝ)) x

def flatBound (p : ℚ[X]) : ℚ := ∑ n ∈ p.support, |p.coeff n| * n.factorial

theorem flatBound_nonneg (p : ℚ[X]) : 0 ≤ flatBound p := by
  apply Finset.sum_nonneg
  intro n _
  positivity

theorem flatJet_bound (p : ℚ[X]) (x : ℝ) : |flatJet p x| ≤ (flatBound p : ℝ) := by
  simpa [flatJet, Polynomial.eval_map, flatBound] using
    expNegInvGlue.abs_eval₂_inv_mul_le p (Rat.castHom ℝ) 0 x

inductive JetExpr where
  | const : ℚ → JetExpr
  | id : JetExpr
  | add : JetExpr → JetExpr → JetExpr
  | mul : JetExpr → JetExpr → JetExpr
  | affine : ℚ → ℚ → JetExpr → JetExpr
  | flat : ℚ[X] → JetExpr
  | reciprocal : JetExpr

namespace JetExpr

def eval : JetExpr → ℝ → ℝ
  | .const q => fun _ => q
  | .id => fun x => x
  | .add f g => fun x => f.eval x + g.eval x
  | .mul f g => fun x => f.eval x * g.eval x
  | .affine a b f => fun x => f.eval ((a:ℝ)*x+b)
  | .flat p => flatJet p
  | .reciprocal => expNegInvGlue.denom⁻¹

theorem smooth (f : JetExpr) : ContDiff ℝ (⊤ : ℕ∞) f.eval := by
  induction f with
  | const q => exact contDiff_const
  | id => exact contDiff_id
  | add f g hf hg => exact hf.add hg
  | mul f g hf hg => exact hf.mul hg
  | affine a b f hf => exact hf.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  | flat p => exact flatJet_smooth p
  | reciprocal => exact expNegInvGlue.contDiff_inv_denom

def diff : JetExpr → JetExpr
  | .const _ => .const 0
  | .id => .const 1
  | .add f g => .add f.diff g.diff
  | .mul f g => .add (.mul f.diff g) (.mul f g.diff)
  | .affine a b f => .mul (.const a) (.affine a b f.diff)
  | .flat p => .flat (flatNext p)
  | .reciprocal => .mul (.mul (.const (-1)) (.mul .reciprocal .reciprocal))
      (.add (.flat (Polynomial.X^2)) (.mul (.const (-1)) (.affine (-1) 1 (.flat (Polynomial.X^2)))))

theorem diff_correct (f : JetExpr) (x : ℝ) : HasDerivAt f.eval (f.diff.eval x) x := by
  induction f generalizing x with
  | const q => simpa [diff,eval] using hasDerivAt_const x (q:ℝ)
  | id =>
      simp only [diff, eval, Rat.cast_one]
      exact hasDerivAt_id x
  | add f g hf hg => exact (hf x).add (hg x)
  | mul f g hf hg => exact (hf x).mul (hg x)
  | affine a b f hf =>
      convert (hf ((a:ℝ)*x+b)).comp x
        (((hasDerivAt_const x (a:ℝ)).mul (hasDerivAt_id x)).add (hasDerivAt_const x (b:ℝ))) using 1
      all_goals first | rfl | simp [diff,eval,mul_comm]
  | flat p => exact flatJet_hasDerivAt p x
  | reciprocal =>
      simpa [diff, eval, flatJet, expNegInvGlue.invPowMul, sub_eq_add_neg, add_comm, pow_two] using
        expNegInvGlue.hasDerivAt_inv_denom x

def nth (f : JetExpr) : ℕ → JetExpr
  | 0 => f
  | n+1 => (f.nth n).diff

theorem nth_correct (f : JetExpr) (n : ℕ) : (f.nth n).eval = iteratedDeriv n f.eval := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [nth, iteratedDeriv_succ, ← ih]
      exact funext (fun x => ((f.nth n).diff_correct x).deriv.symm)

def bound : JetExpr → ℚ → ℚ
  | .const q, _ => |q|
  | .id, R => |R|
  | .add f g, R => f.bound R + g.bound R
  | .mul f g, R => f.bound R * g.bound R
  | .affine a b f, R => f.bound (|a| * |R| + |b|)
  | .flat p, _ => flatBound p
  | .reciprocal, _ => 9

theorem bound_nonneg (f : JetExpr) (R : ℚ) : 0 ≤ f.bound R := by
  induction f generalizing R with
  | const q => exact abs_nonneg q
  | id => exact abs_nonneg R
  | add f g hf hg => exact add_nonneg (hf _) (hg _)
  | mul f g hf hg => exact mul_nonneg (hf _) (hg _)
  | affine a b f hf => exact hf _
  | flat p => exact flatBound_nonneg p
  | reciprocal => norm_num [bound]

theorem bound_correct (f : JetExpr) (R : ℚ) (x : ℝ) (hx : |x| ≤ |(R:ℝ)|) :
    |f.eval x| ≤ (f.bound R:ℝ) := by
  induction f generalizing R x with
  | const q => simp [eval,bound]
  | id => simpa [eval,bound] using hx
  | add f g hf hg =>
      simpa only [eval,bound,Rat.cast_add] using
        (abs_add_le (f.eval x) (g.eval x)).trans (add_le_add (hf _ _ hx) (hg _ _ hx))
  | mul f g hf hg =>
      simpa only [eval,bound,Rat.cast_mul,abs_mul] using
        mul_le_mul (hf _ _ hx) (hg _ _ hx) (abs_nonneg _) (by exact_mod_cast f.bound_nonneg R)
  | affine a b f hf =>
      apply hf
      simp only [Rat.cast_add,Rat.cast_mul,Rat.cast_abs]
      rw [abs_of_nonneg (by positivity : 0 ≤ |(a:ℝ)| * |(R:ℝ)| + |(b:ℝ)|)]
      exact (abs_add_le _ _).trans (add_le_add
        (by simpa only [abs_mul] using mul_le_mul_of_nonneg_left hx (abs_nonneg (a:ℝ))) le_rfl)
  | flat p => exact flatJet_bound p x
  | reciprocal => simpa [eval, bound, expNegInvGlue.denom] using expNegInvGlue.abs_inv_denom_le x

theorem nth_bound (f : JetExpr) (n : ℕ) (R : ℚ) (x : ℝ) (hx : |x| ≤ |(R:ℝ)|) :
    |iteratedDeriv n f.eval x| ≤ ((f.nth n).bound R:ℝ) := by
  rw [← nth_correct]
  exact bound_correct _ _ _ hx

end JetExpr

end Solenoidal
end

end OAI
