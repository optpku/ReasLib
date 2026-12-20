/-
Source: https://github.com/openai/math
-/

/- Adapted from openai/math, lean/OAI/MathematicalPhysics/NavierStokes/VelocityDetection/SmoothExpressions.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
import ReasLib.Analysis.Real.RatBall.Exp
import ReasLib.Analysis.FluidMechanics.NavierStokes.VelocityDetection.Expanding
import ReasLib.Analysis.FluidMechanics.NavierStokes.VelocityDetection.CenterPaths
import ReasLib.Analysis.FluidMechanics.NavierStokes.VelocityDetection.TailDifferentiability
import ReasLib.Analysis.SpecialFunctions.SmoothTransitionBounds

namespace OAI

noncomputable section
namespace VelocityDetection.Effective
open Polynomial Set Function Filter
open scoped BigOperators Topology ContDiff

abbrev Poly := List (ℕ × ℚ)

noncomputable def poly : Poly → Polynomial ℝ
  | [] => 0
  | (k,q)::ps => Polynomial.C (q:ℝ)*Polynomial.X^k + poly ps

def nextPoly : Poly → Poly
  | [] => []
  | (k,q)::ps => (k+2,q)::(k+1,-q*k)::nextPoly ps

noncomputable def flat (p : Poly) (x : ℝ) : ℝ :=
  (poly p).eval x⁻¹ * expNegInvGlue x

theorem poly_next (p : Poly) : poly (nextPoly p) = X^2*(poly p-(poly p).derivative) := by
  induction p with
  | nil => simp [poly,nextPoly]
  | cons kq ps ih =>
    rcases kq with ⟨k,q⟩
    simp only [poly,nextPoly,ih,Polynomial.derivative_add,Polynomial.derivative_C_mul,
      Polynomial.derivative_X_pow,Rat.cast_mul,Rat.cast_neg,Rat.cast_natCast]
    cases k with
    | zero => simp; ring
    | succ k => simp only [Nat.succ_sub_one,Nat.cast_add,Nat.cast_one,pow_succ,map_mul,map_add,map_neg,map_one]; ring

theorem hasDerivAt_flat (p : Poly) (x : ℝ) :
    HasDerivAt (flat p) (flat (nextPoly p) x) x := by
  change HasDerivAt (fun y => (poly p).eval y⁻¹ * expNegInvGlue y)
    ((poly (nextPoly p)).eval x⁻¹ * expNegInvGlue x) x
  rw [poly_next]
  exact expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (poly p) x

@[fun_prop] theorem contDiff_flat (p : Poly) : ContDiff ℝ ∞ (flat p) :=
  expNegInvGlue.contDiff_polynomial_eval_inv_mul _

def polyBound : Poly → ℚ
  | [] => 0
  | (k,q)::ps => |q| *k.factorial + polyBound ps

theorem polyBound_nonneg (p : Poly) : 0 ≤ polyBound p := by
  induction p with
  | nil => rfl
  | cons kq ps ih =>
    rcases kq with ⟨k,q⟩
    exact add_nonneg (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) ih

theorem flat_bound (p : Poly) (x : ℝ) : |flat p x| ≤ (polyBound p : ℝ) := by
  induction p with
  | nil => simp [flat, poly, polyBound]
  | cons kq ps ih =>
    rcases kq with ⟨k,q⟩
    have he : flat ((k,q)::ps) x = (q : ℝ) * expNegInvGlue.invPowMul k x + flat ps x := by
      simp [flat, poly, expNegInvGlue.invPowMul, add_mul, mul_assoc]
    rw [he]
    refine (abs_add_le _ _).trans ?_
    simpa only [abs_mul, polyBound, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast,
      Rat.cast_abs] using add_le_add (mul_le_mul_of_nonneg_left
        (expNegInvGlue.abs_invPowMul_le k x) (abs_nonneg (q : ℝ))) ih

theorem flat_lipschitz (p : Poly) (x y : ℝ) :
    |flat p x-flat p y| ≤ (polyBound (nextPoly p):ℝ)*|x-y| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := flat p) (f' := flat (nextPoly p)) (s := (Set.univ : Set ℝ))
    (fun z _ => (hasDerivAt_flat p z).hasDerivWithinAt)
    (fun z _ => by simpa only [Real.norm_eq_abs] using flat_bound (nextPoly p) z)
    convex_univ (Set.mem_univ y) (Set.mem_univ x)
  simpa only [Real.norm_eq_abs] using h

@[simp] theorem flat_zero (p : Poly) : flat p 0 = 0 := by simp [flat]

inductive Expr (n : ℕ) where
  | rat : ℚ → Expr n
  | var : Fin n → Expr n
  | add : Expr n → Expr n → Expr n
  | neg : Expr n → Expr n
  | mul : Expr n → Expr n → Expr n
  | inv : Expr n → Expr n
  | flat : Poly → Expr n → Expr n
  deriving Inhabited

end VelocityDetection.Effective
end

noncomputable section
namespace VelocityDetection.Effective.Expr
open Polynomial Set Function Filter
open scoped BigOperators Topology ContDiff
variable {n : ℕ}

noncomputable def eval (x : Fin n → ℝ) : Expr n → ℝ
  | .rat q => q
  | .var i => x i
  | .add a b => a.eval x + b.eval x
  | .neg a => -a.eval x
  | .mul a b => a.eval x * b.eval x
  | .inv a => (a.eval x)⁻¹
  | .flat p a => Effective.flat p (a.eval x)

def Valid (x : Fin n → ℝ) : Expr n → Prop
  | .rat _ => True
  | .var _ => True
  | .add a b => a.Valid x ∧ b.Valid x
  | .neg a => a.Valid x
  | .mul a b => a.Valid x ∧ b.Valid x
  | .inv a => a.Valid x ∧ a.eval x ≠ 0
  | .flat _ a => a.Valid x

def diff (i : Fin n) : Expr n → Expr n
  | .rat _ => .rat 0
  | .var j => .rat (if i=j then 1 else 0)
  | .add a b => .add (a.diff i) (b.diff i)
  | .neg a => .neg (a.diff i)
  | .mul a b => .add (.mul (a.diff i) b) (.mul a (b.diff i))
  | .inv a => .neg (.mul (a.diff i) (.mul (.inv a) (.inv a)))
  | .flat p a => .mul (.flat (nextPoly p) a) (a.diff i)

theorem valid_diff {x : Fin n → ℝ} (e : Expr n) (h : e.Valid x) (i : Fin n) :
    (e.diff i).Valid x := by
  induction e with
  | rat | var => trivial
  | add a b ha hb => exact ⟨ha h.1,hb h.2⟩
  | neg a ha => exact ha h
  | mul a b ha hb => exact ⟨⟨ha h.1,h.2⟩,⟨h.1,hb h.2⟩⟩
  | inv a ha => exact ⟨ha h.1,⟨h,h⟩⟩
  | flat p a ha => exact ⟨h,ha h⟩

theorem continuousAt_eval {x : Fin n → ℝ} (e : Expr n) (h : e.Valid x) :
    ContinuousAt (fun y => e.eval y) x := by
  induction e with
  | rat => exact continuousAt_const
  | var i => exact (continuous_apply i).continuousAt
  | add a b ha hb => exact (ha h.1).add (hb h.2)
  | neg a ha => exact (ha h).neg
  | mul a b ha hb => exact (ha h.1).mul (hb h.2)
  | inv a ha => exact (ha h.1).inv₀ h.2
  | flat p a ha => exact (contDiff_flat p).continuous.continuousAt.comp (ha h)

theorem valid_eventually {x : Fin n → ℝ} (e : Expr n) (h : e.Valid x) :
    ∀ᶠ y in 𝓝 x, e.Valid y := by
  induction e with
  | rat | var => exact Filter.Eventually.of_forall (fun _ => trivial)
  | add a b ha hb | mul a b ha hb => exact (ha h.1).and (hb h.2)
  | neg a ha | flat _ a ha => exact ha h
  | inv a ha => exact (ha h.1).and ((a.continuousAt_eval h.1).eventually_ne h.2)

theorem hasDerivAt_eval {x : Fin n → ℝ} (e : Expr n) (h : e.Valid x) (i : Fin n) :
    HasDerivAt (fun s => e.eval (Function.update x i s)) ((e.diff i).eval x) (x i) := by
  induction e with
  | rat q => simpa only [diff,eval,Rat.cast_zero] using hasDerivAt_const (x i) (q:ℝ)
  | var j =>
    by_cases hij : i=j
    · subst j
      convert! hasDerivAt_id (x i) using 1 <;> simp [eval,diff]
      rfl
    · simpa [eval,diff,hij,Ne.symm hij] using hasDerivAt_const (x i) (x j)
  | add a b ha hb => exact (ha h.1).add (hb h.2)
  | neg a ha => exact (ha h).neg
  | mul a b ha hb =>
    convert! (ha h.1).mul (hb h.2) using 1
    first | rfl | simp only [Function.update_eq_self,diff,eval]
  | inv a ha =>
    convert! (ha h.1).inv (by simpa only [Function.update_eq_self] using h.2) using 1
    try rfl
    simp only [diff,eval,Function.update_eq_self]
    ring
  | flat p a ha =>
    have hh := ha h
    have he : Function.update x i (x i) = x := Function.update_eq_self _ _
    have hf := hasDerivAt_flat p (a.eval (Function.update x i (x i)))
    convert! hf.comp (x i) hh using 1
    first | rfl | simp only [he,diff,eval]

def jet : List (Fin n) → Expr n → Expr n
  | [], e => e
  | i::is, e => jet is (e.diff i)

theorem valid_jet {x : Fin n → ℝ} (e : Expr n) (h : e.Valid x) (is : List (Fin n)) :
    (e.jet is).Valid x := by
  induction is generalizing e with
  | nil => exact h
  | cons i is ih => exact ih _ (e.valid_diff h i)

end VelocityDetection.Effective.Expr
end

noncomputable section
namespace VelocityDetection.Effective
open Set Filter Function
open scoped BigOperators Topology

def polyEval : Poly → ℚ → ℚ
  | [], _ => 0
  | (k,q)::ps, x => q*x^k+polyEval ps x

theorem cast_polyEval (p : Poly) (q : ℚ) :
    (polyEval p q:ℝ) = (poly p).eval (q:ℝ) := by
  induction p with
  | nil => simp [polyEval,poly]
  | cons kq ps ih =>
    rcases kq with ⟨k,c⟩
    simp [polyEval,poly,ih]

def flatRound (p : Poly) (q : ℚ) (n : ℕ) : RatBall :=
  if q ≤ 0 then ⟨0,0⟩ else
  if |q⁻¹|/(n+1) ≤ (1/2:ℚ) ∧
      |polyEval p q⁻¹| *RatBall.expError (-q⁻¹) n ≤ polyBound (nextPoly p)*|q| then
    ⟨polyEval p q⁻¹*RatBall.expSum (-q⁻¹) n,|polyEval p q⁻¹| *RatBall.expError (-q⁻¹) n⟩
  else ⟨0,polyBound (nextPoly p)*|q|⟩

theorem flatRound_contains (p : Poly) (q : ℚ) (n : ℕ) :
    (flatRound p q n).Contains (flat p (q:ℝ)) := by
  unfold RatBall.Contains flatRound
  split_ifs with hq he
  · have hh : (q:ℝ) ≤ 0 := by exact_mod_cast hq
    simp [flat,expNegInvGlue.zero_of_nonpos hh]
  · have hp : (0:ℝ) < q := by exact_mod_cast lt_of_not_ge hq
    have hh := RatBall.exp_error (q := -q⁻¹) (n := n) (by simpa only [abs_neg] using he.1)
    simp only [flat,expNegInvGlue,ite_eq_right (not_le_of_gt hp),
      Rat.cast_mul,cast_polyEval,Rat.cast_inv]
    rw [← mul_sub,abs_mul]
    convert mul_le_mul_of_nonneg_left hh (abs_nonneg ((poly p).eval (q:ℝ)⁻¹)) using 1 <;>
      first | rfl | simp only [Rat.cast_neg,Rat.cast_inv,Rat.cast_abs,cast_polyEval]
  · simpa only [RatBall.center,RatBall.radius,Rat.cast_zero,sub_zero,flat_zero,Rat.cast_mul,Rat.cast_abs]
      using flat_lipschitz p (q:ℝ) 0

theorem flatRound_radius_nonneg (p : Poly) (q : ℚ) (n : ℕ) :
    0 ≤ (flatRound p q n).radius := (flatRound_contains p q n).radius_nonneg

theorem flatRound_small_bound (p : Poly) (q : ℚ) (n : ℕ) :
    (flatRound p q n).radius ≤ polyBound (nextPoly p)*|q| := by
  unfold flatRound
  split_ifs with hq he
  · exact mul_nonneg (polyBound_nonneg _) (abs_nonneg _)
  · exact he.2
  · exact le_rfl

theorem flatRound_exp_bound (p : Poly) {q : ℚ} (hq : 0 < q) (n : ℕ)
    (he : |q⁻¹|/(n+1) ≤ (1/2:ℚ)) :
    (flatRound p q n).radius ≤ |polyEval p q⁻¹| *RatBall.expError (-q⁻¹) n := by
  unfold flatRound
  rw [ite_eq_right (not_le_of_gt hq)]
  split_ifs with h
  · exact le_rfl
  · exact le_of_lt (lt_of_not_ge (fun hh => h ⟨he,hh⟩))

theorem flatRound_nonpos (p : Poly) {q : ℚ} (hq : q ≤ 0) (n : ℕ) :
    flatRound p q n = ⟨0,0⟩ := by simp only [flatRound,ite_eq_left hq]

theorem flatRound_radius_tendsto (p : Poly) {q : ℕ → ℚ} {x : ℝ}
    {κ : ℕ → ℕ} (hκ : Tendsto κ atTop atTop)
    (hq : Tendsto (fun n => (q n:ℝ)) atTop (𝓝 x)) :
    Tendsto (fun n => ((flatRound p (q n) (κ n)).radius:ℝ)) atTop (𝓝 0) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have he := hq.eventually_lt_const hx
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with n hn
    rw [flatRound_nonpos p (by exact_mod_cast hn.le)]
    norm_num
  · apply squeeze_zero (fun n => by exact_mod_cast flatRound_radius_nonneg p (q n) (κ n))
      (g := fun n => (polyBound (nextPoly p):ℝ)*|(q n:ℝ)|)
      (fun n => by exact_mod_cast flatRound_small_bound p (q n) (κ n))
    simpa using hq.abs.const_mul (polyBound (nextPoly p):ℝ)
  · have hi := hq.inv₀ (ne_of_gt hx)
    have hp := hq.eventually_const_lt hx
    have he := RatBall.expError_tendsto (q := fun n => -(q n)⁻¹)
      (x := -x⁻¹) (by simpa only [Rat.cast_neg, Rat.cast_inv] using hi.neg) hκ
    have hv : Tendsto (fun n => (polyEval p (q n)⁻¹:ℝ)) atTop (𝓝 ((poly p).eval x⁻¹)) := by
      simpa only [cast_polyEval,Rat.cast_inv,Function.comp_def] using ((poly p).continuous.tendsto x⁻¹).comp hi
    have he' : Tendsto (fun n => (|polyEval p (q n)⁻¹| *RatBall.expError (-(q n)⁻¹) (κ n):ℝ)) atTop (𝓝 0) := by
      simpa only [Rat.cast_mul,Rat.cast_abs,mul_zero] using hv.abs.mul he
    have hden : Tendsto (fun n : ℕ => (κ n+1:ℝ)) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hκ)
    have hr : Tendsto (fun n : ℕ => |(q n : ℝ)⁻¹| / (κ n + 1 : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, Function.comp_def] using hi.abs.mul (tendsto_inv_atTop_zero.comp hden)
    have hs := hr.eventually_lt_const (show (0:ℝ)<1/2 by norm_num)
    apply squeeze_zero' (g := fun n => (|polyEval p (q n)⁻¹| *RatBall.expError (-(q n)⁻¹) (κ n):ℝ))
      (Filter.Eventually.of_forall (fun n => by exact_mod_cast flatRound_radius_nonneg p (q n) (κ n)))
      (by
        filter_upwards [hp, hs] with n hpn hsn
        have hrn : |(q n)⁻¹| / (κ n + 1) ≤ (1/2 : ℚ) := by
          apply Rat.cast_le (K := ℝ) |>.mp
          simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_one,
            Rat.cast_ofNat, Rat.cast_abs, Rat.cast_inv] using hsn.le
        exact_mod_cast flatRound_exp_bound p (by exact_mod_cast hpn) (κ n) hrn)
      he'

end VelocityDetection.Effective
end

noncomputable section
namespace VelocityDetection.Effective

/-- Include the uncertainty of the input using the derivative bound. -/
def flatBall (p : Poly) (a : RatBall) (k : ℕ) : RatBall :=
  let b := flatRound p a.center k
  ⟨b.center, b.radius + polyBound (nextPoly p) * a.radius⟩

theorem flatBall_contains (p : Poly) {a : RatBall} {x : ℝ} (ha : a.Contains x) (k : ℕ) :
    (flatBall p a k).Contains (flat p x) := by
  have hb := flatRound_contains p a.center k
  have hB : (0 : ℝ) ≤ (polyBound (nextPoly p) : ℝ) := Rat.cast_nonneg.mpr (polyBound_nonneg _)
  have hL := (flat_lipschitz p x (a.center : ℝ)).trans (mul_le_mul_of_nonneg_left ha hB)
  simp only [RatBall.Contains, flatBall, Rat.cast_add, Rat.cast_mul]
  rw [add_comm]
  exact (abs_sub_le _ _ _).trans (add_le_add hL hb)

end VelocityDetection.Effective
end

end OAI
