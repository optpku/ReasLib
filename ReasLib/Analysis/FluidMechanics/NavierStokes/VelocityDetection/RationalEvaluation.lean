/-
Source: https://github.com/openai/math
-/

/- Adapted from openai/math, lean/OAI/MathematicalPhysics/NavierStokes/VelocityDetection/RationalEvaluation.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
import ReasLib.Analysis.FluidMechanics.NavierStokes.VelocityDetection.SmoothExpressions

namespace OAI

noncomputable section
namespace VelocityDetection.Effective
open Filter
open scoped Topology

theorem converges_flat (p : Poly) {a : ℕ → RatBall} {x : ℝ} (ha : RatBall.Converges a x)
    {κ : ℕ → ℕ} (hκ : Tendsto κ atTop atTop) :
    RatBall.Converges (fun k => flatBall p (a k) (κ k)) (flat p x) := by
  have hr := flatRound_radius_tendsto p hκ ha.1
  have hf : Tendsto (fun k => flat p ((a k).center:ℝ)) atTop (𝓝 (flat p x)) :=
    (contDiff_flat p).continuous.continuousAt.tendsto.comp ha.1
  have hc : Tendsto (fun k => ((flatRound p (a k).center (κ k)).center:ℝ)) atTop (𝓝 (flat p x)) := by
    apply tendsto_of_tendsto_of_dist hf
    apply squeeze_zero (fun k => dist_nonneg) (fun k => ?_) hr
    simpa only [Real.dist_eq, RatBall.Contains] using flatRound_contains p (a k).center (κ k)
  refine ⟨hc,?_⟩
  simpa only [flatBall,Rat.cast_add,Rat.cast_mul,mul_zero,zero_add] using
    (hr.add (ha.2.const_mul (polyBound (nextPoly p):ℝ)))

end VelocityDetection.Effective
end

noncomputable section
namespace VelocityDetection.Effective.Expr
open Set Filter Function
open scoped Topology
variable {n : ℕ}

def round (a : Fin n → RatBall) (k : ℕ) : Expr n → RatBall :=
  Expr.rec (motive := fun _ => RatBall)
    RatBall.point a
    (fun _ _ e f => e.add f)
    (fun _ e => e.neg)
    (fun _ _ e f => e.mul f)
    (fun _ e => e.inv)
    (fun p _ e => flatBall p e k)

def safe (a : Fin n → RatBall) (k : ℕ) : Expr n → Bool :=
  Expr.rec (motive := fun _ => Bool)
    (fun _ => true) (fun _ => true)
    (fun _ _ e f => e && f)
    (fun _ e => e)
    (fun _ _ e f => e && f)
    (fun e safe_e => safe_e && (e.round a k).invSafe)
    (fun _ _ e => e)

theorem round_contains (e : Expr n) {a : Fin n → RatBall} {x : Fin n → ℝ}
    (ha : ∀ i, (a i).Contains (x i)) (k : ℕ) (hs : e.safe a k = true) :
    (e.round a k).Contains (e.eval x) := by
  induction e with
  | rat q => exact RatBall.contains_point q
  | var i => exact ha i
  | add e f he hf => exact RatBall.Contains.add (he (Bool.and_eq_true_iff.mp hs).1) (hf (Bool.and_eq_true_iff.mp hs).2)
  | neg e he => exact RatBall.Contains.neg (he hs)
  | mul e f he hf => exact RatBall.Contains.mul (he (Bool.and_eq_true_iff.mp hs).1) (hf (Bool.and_eq_true_iff.mp hs).2)
  | inv e he => exact RatBall.Contains.inv (he (Bool.and_eq_true_iff.mp hs).1) (Bool.and_eq_true_iff.mp hs).2
  | flat p e he => exact flatBall_contains p (he hs) k

theorem round_converges (e : Expr n) {a : ℕ → Fin n → RatBall} {x : Fin n → ℝ}
    (ha : ∀ i, RatBall.Converges (fun k => a k i) (x i)) (hv : e.Valid x)
    {κ : ℕ → ℕ} (hκ : Tendsto κ atTop atTop) :
    RatBall.Converges (fun k => e.round (a k) (κ k)) (e.eval x) ∧
      ∀ᶠ k in atTop, e.safe (a k) (κ k) = true := by
  induction e with
  | rat q => exact ⟨RatBall.converges_point q,Eventually.of_forall (fun _ => rfl)⟩
  | var i => exact ⟨ha i,Eventually.of_forall (fun _ => rfl)⟩
  | add e f he hf | mul e f he hf =>
    obtain ⟨hec,hes⟩ := he hv.1
    obtain ⟨hfc,hfs⟩ := hf hv.2
    constructor
    · first | exact RatBall.Converges.add hec hfc | exact RatBall.Converges.mul hec hfc
    · filter_upwards [hes,hfs] with k hk hk'
      exact Bool.and_eq_true_iff.mpr ⟨hk,hk'⟩
  | neg e he =>
    obtain ⟨hc,hs⟩ := he hv
    exact ⟨RatBall.Converges.neg hc,hs⟩
  | flat p e he =>
    obtain ⟨hc,hs⟩ := he hv
    exact ⟨converges_flat p hc hκ,hs⟩
  | inv e he =>
    obtain ⟨hc,hs⟩ := he hv.1
    refine ⟨RatBall.Converges.inv hc hv.2,?_⟩
    filter_upwards [hs,RatBall.Converges.eventually_invSafe hc hv.2] with k hk hk'
    exact Bool.and_eq_true_iff.mpr ⟨hk,hk'⟩

end VelocityDetection.Effective.Expr
end

noncomputable section
namespace VelocityDetection.Effective
open Set Filter Function
open scoped Topology

noncomputable def coordinateD {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  deriv (fun s => f (update x i s)) (x i)

noncomputable def mixedD {n : ℕ} : List (Fin n) → ((Fin n → ℝ) → ℝ) → (Fin n → ℝ) → ℝ
  | [], f => f
  | i::is, f => mixedD is (coordinateD i f)

theorem coordinateD_congr {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (h : f =ᶠ[𝓝 x] g) (i : Fin n) : coordinateD i f x = coordinateD i g x := by
  have hc : Continuous (fun s : ℝ => update x i s) := continuous_const.update i continuous_id
  have ht : Tendsto (fun s : ℝ => update x i s) (𝓝 (x i)) (𝓝 x) := by
    simpa only [update_eq_self] using hc.continuousAt.tendsto (x := x i)
  exact (h.comp_tendsto ht).deriv_eq

theorem mixedD_congr {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (h : f =ᶠ[𝓝 x] g) (is : List (Fin n)) : mixedD is f x = mixedD is g x := by
  induction is generalizing f g with
  | nil => exact h.self_of_nhds
  | cons i is ih =>
    apply ih
    exact h.eventually_nhds.mono (fun _ hy => coordinateD_congr hy i)

end VelocityDetection.Effective
end

noncomputable section
namespace VelocityDetection.Effective.Expr
open Set Filter Function
open scoped Topology
variable {n : ℕ}

theorem coordinateD_eval {x : Fin n → ℝ} (e : Expr n) (h : e.Valid x) (i : Fin n) :
    coordinateD i (fun y => e.eval y) x = (e.diff i).eval x :=
  (e.hasDerivAt_eval h i).deriv

theorem mixedD_eval {x : Fin n → ℝ} (e : Expr n) (h : e.Valid x) (is : List (Fin n)) :
    mixedD is (fun y => e.eval y) x = (e.jet is).eval x := by
  induction is generalizing e with
  | nil => rfl
  | cons i is ih =>
    change mixedD is (coordinateD i (fun y => e.eval y)) x = (jet is (e.diff i)).eval x
    rw [mixedD_congr ((e.valid_eventually h).mono (fun y hy => e.coordinateD_eval hy i)) is]
    exact ih _ (e.valid_diff h i)

end VelocityDetection.Effective.Expr
end

noncomputable section
namespace VelocityDetection.Effective
open Set Filter Function
open scoped Topology

def accuracy (k : ℕ) : ℚ := (1/2)^k

def Names {n : ℕ} (q : Fin n → ℕ → ℚ) (x : Fin n → ℝ) : Prop :=
  ∀ i k, |x i-(q i k:ℝ)| ≤ (accuracy k:ℝ)

def inputBall {n : ℕ} (q : Fin n → ℕ → ℚ) (k : ℕ) (i : Fin n) : RatBall :=
  ⟨q i k,accuracy k⟩

theorem accuracy_nonneg (k : ℕ) : 0 ≤ accuracy k := by unfold accuracy; positivity

theorem accuracy_tendsto : Tendsto (fun k => (accuracy k:ℝ)) atTop (𝓝 0) := by
  simpa only [accuracy,Rat.cast_pow,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1))

theorem inputBall_approximates {n : ℕ} {q : Fin n → ℕ → ℚ} {x : Fin n → ℝ}
    (hq : Names q x) (i : Fin n) :
    RatBall.Approximates (fun k => inputBall q k i) (x i) :=
  ⟨hq i, accuracy_tendsto⟩

def trial {n : ℕ} (e : Expr n) (is : List (Fin n)) (q : Fin n → ℕ → ℚ)
    (ε : ℚ) (k : ℕ) : Option ℚ :=
  let d := e.jet is
  let a := inputBall q k
  if d.safe a k && decide ((d.round a k).radius ≤ ε) then some (d.round a k).center else none

theorem trial_correct {n : ℕ} (e : Expr n) (is : List (Fin n))
    {q : Fin n → ℕ → ℚ} {x : Fin n → ℝ} (hq : Names q x) (he : e.Valid x)
    (ε : ℚ) (k : ℕ) {r : ℚ} (h : trial e is q ε k = some r) :
    |mixedD is (fun y => e.eval y) x-(r:ℝ)| ≤ (ε:ℝ) := by
  dsimp only [trial] at h
  split_ifs at h with ht
  · have hh := Bool.and_eq_true_iff.mp ht
    have hp : ((e.jet is).round (inputBall q k) k).radius ≤ ε := of_decide_eq_true hh.2
    cases Option.some.inj h
    rw [e.mixedD_eval he is]
    exact ((e.jet is).round_contains (fun i => (inputBall_approximates hq i).contains k) k hh.1).trans
      (by exact_mod_cast hp)

theorem trial_terminates {n : ℕ} (e : Expr n) (is : List (Fin n))
    {q : Fin n → ℕ → ℚ} {x : Fin n → ℝ} (hq : Names q x) (he : e.Valid x)
    {ε : ℚ} (hε : 0 < ε) : ∃ k r, trial e is q ε k = some r := by
  obtain ⟨hc,hs⟩ := (e.jet is).round_converges (fun i => (inputBall_approximates hq i).converges) (e.valid_jet he is) (κ := fun k => k) tendsto_id
  have hh := hc.2.eventually_lt_const (show (0:ℝ) < (ε:ℝ) by exact_mod_cast hε)
  obtain ⟨k,hk,hke⟩ := (hs.and hh).exists
  refine ⟨k,((e.jet is).round (inputBall q k) k).center,?_⟩
  have hp : ((e.jet is).round (inputBall q k) k).radius ≤ ε := by exact_mod_cast hke.le
  simp only [trial,hk,decide_eq_true hp,Bool.true_and,ite_true]

end VelocityDetection.Effective
end

end OAI
