/-
Source: https://github.com/openai/math
-/

/- Adapted from openai/math, lean/OAI/MathematicalPhysics/RapidForcing/EffectiveProfiles.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
import ReasLib.Analysis.FluidMechanics.NavierStokes.Support.MathematicalPhysics.RapidForcing.SchwartzRestriction
import ReasLib.Analysis.SpecialFunctions.SmoothTransitionBounds

namespace OAI

section

open scoped BigOperators Polynomial Topology
open Set Filter

namespace RapidForcing
namespace EffectiveProfile

abbrev GluePoly := List (ℚ × ℕ)

def glueDiff : GluePoly → GluePoly
  | [] => []
  | (a, n) :: p => (a, n + 2) :: (-(n : ℚ) * a, n + 1) :: glueDiff p

def glueBound : GluePoly → ℚ
  | [] => 0
  | (a, n) :: p => |a| * (n.factorial : ℚ) + glueBound p

noncomputable def glue : GluePoly → ℝ → ℝ
  | [], _ => 0
  | (a, n) :: p, x => (a : ℝ) * expNegInvGlue.invPowMul n x + glue p x

lemma glueBound_nonneg (p : GluePoly) : 0 ≤ glueBound p := by
  induction p with
  | nil => rfl
  | cons a p ih => rcases a with ⟨a, n⟩; dsimp [glueBound]; positivity

lemma hasDerivAt_glue (p : GluePoly) (x : ℝ) :
    HasDerivAt (glue p) (glue (glueDiff p) x) x := by
  induction p with
  | nil => exact hasDerivAt_const _ _
  | cons a p ih =>
    rcases a with ⟨a, n⟩
    change HasDerivAt (fun y => (a : ℝ) * expNegInvGlue.invPowMul n y + glue p y) _ x
    convert! ((expNegInvGlue.hasDerivAt_invPowMul n x).const_mul (a : ℝ)).add ih using 1
    simp [glueDiff, glue]; ring

lemma contDiff_glue (p : GluePoly) : ContDiff ℝ (⊤ : ℕ∞) (glue p) := by
  induction p with
  | nil => exact contDiff_const
  | cons a p ih =>
    rcases a with ⟨a, n⟩
    exact (contDiff_const.mul (expNegInvGlue.contDiff_invPowMul n)).add ih

lemma abs_glue_le (p : GluePoly) (x : ℝ) : |glue p x| ≤ (glueBound p : ℝ) := by
  induction p with
  | nil => simp [glue, glueBound]
  | cons a p ih =>
    rcases a with ⟨a, n⟩
    rw [glue]
    refine (abs_add_le _ _).trans ?_
    simpa only [glueBound, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_abs, abs_mul] using
      add_le_add (mul_le_mul_of_nonneg_left (expNegInvGlue.abs_invPowMul_le n x) (abs_nonneg (a : ℝ))) ih

lemma glue_one : glue [(1, 0)] = expNegInvGlue := by
  ext x
  simp [glue, expNegInvGlue.invPowMul]

inductive Expr where
  | const : ℚ → Expr
  | left : GluePoly → Expr
  | right : GluePoly → Expr
  | invDen : ℕ → Expr
  | add : Expr → Expr → Expr
  | mul : Expr → Expr → Expr

noncomputable def Expr.value : Expr → ℝ → ℝ
  | .const q, _ => q
  | .left p, x => glue p x
  | .right p, x => glue p (1 - x)
  | .invDen n, x => expNegInvGlue.invDenomPow n x
  | .add a b, x => a.value x + b.value x
  | .mul a b, x => a.value x * b.value x

def Expr.bound : Expr → ℚ
  | .const q => |q|
  | .left p => glueBound p
  | .right p => glueBound p
  | .invDen n => 9 ^ n
  | .add a b => a.bound + b.bound
  | .mul a b => a.bound * b.bound

def Expr.diff : Expr → Expr
  | .const _ => .const 0
  | .left p => .left (glueDiff p)
  | .right p => .mul (.const (-1)) (.right (glueDiff p))
  | .invDen n => .mul (.mul (.const (-(n : ℚ)))
      (.add (.left (glueDiff [(1, 0)])) (.mul (.const (-1)) (.right (glueDiff [(1, 0)])))))
      (.invDen (n + 1))
  | .add a b => .add a.diff b.diff
  | .mul a b => .add (.mul a.diff b) (.mul a b.diff)

lemma Expr.bound_nonneg (e : Expr) : 0 ≤ e.bound := by
  induction e with
  | const q => exact abs_nonneg q
  | left p => exact glueBound_nonneg p
  | right p => exact glueBound_nonneg p
  | invDen n => change 0 ≤ (9 : ℚ) ^ n; positivity
  | add a b ha hb => exact add_nonneg ha hb
  | mul a b ha hb => exact mul_nonneg ha hb

lemma Expr.abs_value_le (e : Expr) (x : ℝ) : |e.value x| ≤ (e.bound : ℝ) := by
  induction e with
  | const q => simp [value, bound]
  | left p => exact abs_glue_le p x
  | right p => exact abs_glue_le p (1 - x)
  | invDen n =>
    simpa only [value, bound, Rat.cast_pow, Rat.cast_ofNat, expNegInvGlue.invDenomPow,
      expNegInvGlue.denom] using expNegInvGlue.abs_inv_denom_pow_le n x
  | add a b ha hb =>
    exact (abs_add_le _ _).trans (by simpa [bound] using add_le_add ha hb)
  | mul a b ha hb =>
    simpa [value, bound, abs_mul] using
      mul_le_mul ha hb (abs_nonneg _) (by exact_mod_cast a.bound_nonneg)

lemma Expr.hasDerivAt (e : Expr) (x : ℝ) : HasDerivAt e.value (e.diff.value x) x := by
  induction e with
  | const q => simpa [diff, value] using hasDerivAt_const x (q : ℝ)
  | left p => exact hasDerivAt_glue p x
  | right p =>
    convert! (hasDerivAt_glue p (1 - x)).comp x ((hasDerivAt_id x).const_sub 1) using 1
    simp [diff, value, mul_comm]
  | invDen n =>
    refine (expNegInvGlue.hasDerivAt_invDenomPow n x).congr_deriv ?_
    simp [diff, value, glueDiff, glue, sub_eq_add_neg]
  | add a b ha hb => exact ha.add hb
  | mul a b ha hb => exact ha.mul hb

lemma Expr.contDiff (e : Expr) : ContDiff ℝ (⊤ : ℕ∞) e.value := by
  induction e with
  | const q => exact contDiff_const
  | left p => exact contDiff_glue p
  | right p => exact (contDiff_glue p).comp (contDiff_const.sub contDiff_id)
  | invDen n =>
    exact expNegInvGlue.contDiff_invDenomPow n
  | add a b ha hb => exact ha.add hb
  | mul a b ha hb => exact ha.mul hb

lemma Expr.lipschitz (e : Expr) :
    LipschitzWith ⟨(e.diff.bound : ℝ), by exact_mod_cast e.diff.bound_nonneg⟩ e.value := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun x => (e.hasDerivAt x).differentiableAt)
  intro x
  change ‖deriv e.value x‖ ≤ (e.diff.bound : ℝ)
  rw [(e.hasDerivAt x).deriv, Real.norm_eq_abs]
  exact e.diff.abs_value_le x

def switchExpr (n : ℕ) : Expr :=
  Expr.diff^[n] (.mul (.left [(1, 0)]) (.invDen 1))

lemma switchExpr_value (n : ℕ) :
    (switchExpr n).value = iteratedDeriv n Real.smoothTransition := by
  induction n with
  | zero =>
    ext x
    simp [switchExpr, Expr.value, glue_one, expNegInvGlue.invDenomPow, expNegInvGlue.denom, Real.smoothTransition, div_eq_mul_inv]
  | succ n ih =>
    rw [iteratedDeriv_succ, ← ih]
    ext x
    simp only [switchExpr, Function.iterate_succ_apply']
    exact ((switchExpr n).hasDerivAt x).deriv.symm

end EffectiveProfile
end RapidForcing

end

end OAI
