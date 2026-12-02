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

noncomputable def monoGlue (n : ℕ) (x : ℝ) : ℝ := x⁻¹ ^ n * expNegInvGlue x

noncomputable def glue : GluePoly → ℝ → ℝ
  | [], _ => 0
  | (a, n) :: p, x => (a : ℝ) * monoGlue n x + glue p x

lemma glueBound_nonneg (p : GluePoly) : 0 ≤ glueBound p := by
  induction p with
  | nil => rfl
  | cons a p ih => rcases a with ⟨a, n⟩; dsimp [glueBound]; positivity

lemma hasDerivAt_monoGlue (n : ℕ) (x : ℝ) :
    HasDerivAt (monoGlue n) (monoGlue (n + 2) x - n * monoGlue (n + 1) x) x :=
  expNegInvGlue.hasDerivAt_invPowMul n x

lemma hasDerivAt_glue (p : GluePoly) (x : ℝ) :
    HasDerivAt (glue p) (glue (glueDiff p) x) x := by
  induction p with
  | nil => exact hasDerivAt_const _ _
  | cons a p ih =>
    rcases a with ⟨a, n⟩
    change HasDerivAt (fun y => (a : ℝ) * monoGlue n y + glue p y) _ x
    convert! ((hasDerivAt_monoGlue n x).const_mul (a : ℝ)).add ih using 1
    simp [glueDiff, glue]; ring

lemma contDiff_glue (p : GluePoly) : ContDiff ℝ (⊤ : ℕ∞) (glue p) := by
  induction p with
  | nil => exact contDiff_const
  | cons a p ih =>
    rcases a with ⟨a, n⟩
    have hm : ContDiff ℝ (⊤ : ℕ∞) (monoGlue n) := by
      change ContDiff ℝ (⊤ : ℕ∞) (fun x => x⁻¹ ^ n * expNegInvGlue x)
      simpa using
        expNegInvGlue.contDiff_polynomial_eval_inv_mul ((Polynomial.X : ℝ[X]) ^ n)
    exact (contDiff_const.mul hm).add ih

lemma pow_mul_exp_neg_le (y : ℝ) (hy : 0 ≤ y) (n : ℕ) :
    y ^ n * Real.exp (-y) ≤ n.factorial :=
  Real.pow_mul_exp_neg_le_factorial hy n

lemma abs_monoGlue_le (n : ℕ) (x : ℝ) : |monoGlue n x| ≤ (n.factorial : ℝ) :=
  expNegInvGlue.abs_invPowMul_le n x

lemma abs_glue_le (p : GluePoly) (x : ℝ) : |glue p x| ≤ (glueBound p : ℝ) := by
  induction p with
  | nil => simp [glue, glueBound]
  | cons a p ih =>
    rcases a with ⟨a, n⟩
    rw [glue]
    refine (abs_add_le _ _).trans ?_
    simpa only [glueBound, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_abs, abs_mul] using
      add_le_add (mul_le_mul_of_nonneg_left (abs_monoGlue_le n x) (abs_nonneg (a : ℝ))) ih

lemma glue_one : glue [(1, 0)] = expNegInvGlue := by
  ext x
  simp [glue, monoGlue]

lemma denominator_lower (x : ℝ) :
    (1 / 16 : ℝ) ≤ expNegInvGlue x + expNegInvGlue (1 - x) :=
  le_trans (by norm_num : (1 / 16 : ℝ) ≤ 1 / 9) (expNegInvGlue.one_div_nine_le_denom x)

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
  | .invDen n, x => (expNegInvGlue x + expNegInvGlue (1 - x))⁻¹ ^ n
  | .add a b, x => a.value x + b.value x
  | .mul a b, x => a.value x * b.value x

def Expr.bound : Expr → ℚ
  | .const q => |q|
  | .left p => glueBound p
  | .right p => glueBound p
  | .invDen n => 16 ^ n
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
  | invDen n => change 0 ≤ (16 : ℚ) ^ n; positivity
  | add a b ha hb => exact add_nonneg ha hb
  | mul a b ha hb => exact mul_nonneg ha hb

lemma Expr.abs_value_le (e : Expr) (x : ℝ) : |e.value x| ≤ (e.bound : ℝ) := by
  induction e with
  | const q => simp [value, bound]
  | left p => exact abs_glue_le p x
  | right p => exact abs_glue_le p (1 - x)
  | invDen n =>
    have hd := denominator_lower x
    have hp := Real.smoothTransition.pos_denom x
    have hi : (expNegInvGlue x + expNegInvGlue (1 - x))⁻¹ ≤ 16 := by
      simpa using (inv_le_inv₀ hp (by norm_num : (0 : ℝ) < 1 / 16)).2 hd
    simpa only [value, bound, Rat.cast_pow, Rat.cast_ofNat,
      abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hp.le) n)] using
        pow_le_pow_left₀ (inv_nonneg.mpr hp.le) hi n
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
    have hl : HasDerivAt expNegInvGlue (glue (glueDiff [(1, 0)]) x) x := by
      simpa [glue_one, Function.comp_def] using hasDerivAt_glue [(1, 0)] x
    have hr : HasDerivAt (fun y => expNegInvGlue (1 - y))
        (-(glue (glueDiff [(1, 0)]) (1 - x))) x := by
      simpa [glue_one, Function.comp_def] using (hasDerivAt_glue [(1, 0)] (1 - x)).comp x
        ((hasDerivAt_id x).const_sub 1)
    let d : ℝ → ℝ := fun y => expNegInvGlue y + expNegInvGlue (1 - y)
    let a : ℝ := glue (glueDiff [(1, 0)]) x - glue (glueDiff [(1, 0)]) (1 - x)
    have hd : HasDerivAt d a x := by
      convert! hl.add hr using 1
    have hp : d x ≠ 0 := (Real.smoothTransition.pos_denom x).ne'
    have hinv : HasDerivAt (fun y => (d y)⁻¹) (-a * (d x)⁻¹ ^ 2) x := by
      convert! hd.inv hp using 1
      simp [div_eq_mul_inv, inv_pow]
    have hpow (k : ℕ) : HasDerivAt (fun y => (d y)⁻¹ ^ k)
        (-(k : ℝ) * a * (d x)⁻¹ ^ (k + 1)) x := by
      induction k with
      | zero => simpa using hasDerivAt_const x (1 : ℝ)
      | succ k ih =>
        convert! ih.mul hinv using 1
        simp only [Nat.cast_add, Nat.cast_one, pow_succ]; ring
    simpa only [diff, value, Rat.cast_neg, Rat.cast_natCast, Rat.cast_one,
      neg_mul, one_mul, mul_neg, sub_eq_add_neg, d, a] using hpow n
  | add a b ha hb => exact ha.add hb
  | mul a b ha hb => exact ha.mul hb

lemma Expr.contDiff (e : Expr) : ContDiff ℝ (⊤ : ℕ∞) e.value := by
  induction e with
  | const q => exact contDiff_const
  | left p => exact contDiff_glue p
  | right p => exact (contDiff_glue p).comp (contDiff_const.sub contDiff_id)
  | invDen n =>
    exact ((@expNegInvGlue.contDiff ⊤).add
      (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))).inv
        (fun x => (Real.smoothTransition.pos_denom x).ne') |>.pow n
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
    simp [switchExpr, Expr.value, glue_one, Real.smoothTransition, div_eq_mul_inv]
  | succ n ih =>
    rw [iteratedDeriv_succ, ← ih]
    ext x
    simp only [switchExpr, Function.iterate_succ_apply']
    exact ((switchExpr n).hasDerivAt x).deriv.symm

end EffectiveProfile
end RapidForcing

end

end OAI
