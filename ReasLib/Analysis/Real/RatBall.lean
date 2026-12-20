/-
Source: https://github.com/openai/math
-/

/-
Adapted from the OpenAI Navier–Stokes formalization in openai/math at
adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0).
-/
module

public import ReasLib.Analysis.Real.RatInterval
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Rational balls and certified approximations

A center and an absolute error give the same enclosure as two endpoints.
The signed radius allows the empty interval. A proof of containment always
implies a nonnegative radius.

`Contains` certifies a single evaluation. `Converges` is useful for partial
operations whose domain test need only succeed eventually. `Approximates`
combines containment at every stage with convergence of the errors to zero.
-/

@[expose] public section
open Filter
open scoped Topology

/-- Rational center and certified absolute error. -/
structure RatBall where
  center : ℚ
  radius : ℚ
  deriving DecidableEq, Inhabited

namespace RatBall

/-- Store the center and radius as an ordered pair. -/
def equivProd : RatBall ≃ ℚ × ℚ where
  toFun b := (b.center, b.radius)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The corresponding closed interval, possibly empty. -/
def toInterval (b : RatBall) : RatInterval := ⟨b.center - b.radius, b.center + b.radius⟩

/-- Convert between center-radius and endpoint representations. -/
def equivRatInterval : RatBall ≃ RatInterval where
  toFun := toInterval
  invFun I := ⟨(I.lower + I.upper) / 2, (I.upper - I.lower) / 2⟩
  left_inv b := by
    cases b
    simp [toInterval, RatInterval.lower, RatInterval.upper]
  right_inv I := by
    cases I
    simp [toInterval, RatInterval.lower, RatInterval.upper]
    constructor <;> ring

/-- A ball contains a real number if its radius bounds the absolute error. -/
def Contains (b : RatBall) (x : ℝ) : Prop := |x - (b.center : ℝ)| ≤ b.radius

@[simp] theorem toInterval_contains {b : RatBall} {x : ℝ} :
    b.toInterval.Contains x ↔ b.Contains x := by
  simp only [toInterval, RatInterval.Contains, RatInterval.lower, RatInterval.upper,
    Contains, Rat.cast_sub, Rat.cast_add, abs_le]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- An exact rational constant. -/
def point (q : ℚ) : RatBall := ⟨q, 0⟩

/-- Error enclosure for a sum. -/
def add (b c : RatBall) : RatBall := ⟨b.center + c.center, b.radius + c.radius⟩

/-- Error enclosure for the negative of a value. -/
def neg (b : RatBall) : RatBall := ⟨-b.center, b.radius⟩

/-- Error enclosure using the two linear terms and their cross term. -/
def mul (b c : RatBall) : RatBall :=
  ⟨b.center * c.center, |b.center| * c.radius + |c.center| * b.radius + b.radius * c.radius⟩

/-- Enclose natural powers by repeated multiplication. -/
def pow (b : RatBall) : ℕ → RatBall
  | 0 => point 1
  | n + 1 => (b.pow n).mul b

/-- Reciprocal with a known positive lower bound for the enclosed number. -/
def invLower (δ : ℚ) (b : RatBall) : RatBall :=
  ⟨(max δ b.center)⁻¹, b.radius/δ^2⟩

/-- Reciprocal for a ball separated from zero. -/
def inv (a : RatBall) : RatBall :=
  ⟨a.center⁻¹,a.radius/(|a.center| *(|a.center|-a.radius))⟩

/-- Decide whether the ball is separated from zero. -/
def invSafe (a : RatBall) : Bool := decide (a.radius < |a.center|)

@[simp] theorem contains_point (q : ℚ) : (point q).Contains q :=
  toInterval_contains.mp (by
    simpa [toInterval, point, RatInterval.point] using RatInterval.contains_point q)

theorem Contains.radius_nonneg {b : RatBall} {x : ℝ} (h : b.Contains x) : 0 ≤ b.radius := by
  exact_mod_cast (abs_nonneg _).trans h

theorem Contains.abs_center_sub {b : RatBall} {x : ℝ} (h : b.Contains x) :
    |(b.center : ℝ) - x| ≤ (b.radius : ℝ) := by
  rw [abs_sub_comm]
  exact h

theorem Contains.abs_center_le_add {b : RatBall} {x : ℝ} (h : b.Contains x) {B : ℚ}
    (hB : |x| ≤ (B : ℝ)) : |b.center| ≤ B + b.radius := by
  apply Rat.cast_le (K := ℝ) |>.mp
  rw [Rat.cast_abs, Rat.cast_add, add_comm]
  simpa using (abs_sub_le (b.center : ℝ) x 0).trans
    (add_le_add h.abs_center_sub (by simpa using hB))

theorem toInterval_add (b c : RatBall) :
    (b.add c).toInterval = b.toInterval.add c.toInterval := by
  simp [toInterval, add, RatInterval.add, RatInterval.lower, RatInterval.upper]
  constructor <;> ring

theorem toInterval_neg (b : RatBall) : b.neg.toInterval = b.toInterval.neg := by
  simp [toInterval, neg, RatInterval.neg, RatInterval.lower, RatInterval.upper]
  constructor <;> ring

theorem Contains.add {b c : RatBall} {x y : ℝ} (hb : b.Contains x) (hc : c.Contains y) :
    (b.add c).Contains (x + y) := by
  rw [← toInterval_contains, toInterval_add]
  exact (toInterval_contains.mpr hb).add (toInterval_contains.mpr hc)

theorem Contains.neg {b : RatBall} {x : ℝ} (hb : b.Contains x) : b.neg.Contains (-x) := by
  rw [← toInterval_contains, toInterval_neg]
  exact (toInterval_contains.mpr hb).neg

theorem Contains.mul {b c : RatBall} {x y : ℝ} (hb : b.Contains x) (hc : c.Contains y) :
    (b.mul c).Contains (x*y) := by
  have hb0 : (0 : ℝ) ≤ b.radius := by exact_mod_cast hb.radius_nonneg
  dsimp [Contains, RatBall.mul] at *
  push_cast
  calc
    |x*y - (b.center : ℝ)*c.center| =
        |(b.center : ℝ)*(y-c.center)+(c.center : ℝ)*(x-b.center)+
          (x-b.center)*(y-c.center)| := by ring_nf
    _ ≤ |(b.center : ℝ)*(y-c.center)|+|(c.center : ℝ)*(x-b.center)|+
        |(x-b.center)*(y-c.center)| := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = |(b.center : ℝ)| * |y-c.center|+|(c.center : ℝ)| * |x-b.center|+
        |x-b.center| * |y-c.center| := by simp only [abs_mul]
    _ ≤ _ := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hc (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hb (abs_nonneg _)))
        (mul_le_mul hb hc (abs_nonneg _) hb0)

theorem Contains.pow {b : RatBall} {x : ℝ} (h : b.Contains x) (n : ℕ) :
    (b.pow n).Contains (x^n) := by
  induction n with
  | zero => simpa [RatBall.pow] using contains_point 1
  | succ n ih => simpa only [RatBall.pow, pow_succ] using ih.mul h

theorem Contains.invLower {b : RatBall} {x : ℝ} (hb : b.Contains x)
    {δ : ℚ} (hδ : 0 < δ) (hx : (δ : ℝ) ≤ x) : (b.invLower δ).Contains x⁻¹ := by
  have hd : (0 : ℝ) < δ := by exact_mod_cast hδ
  have hp : 0 < x := hd.trans_le hx
  have hm : (δ : ℝ) ≤ max (δ : ℝ) (b.center : ℝ) := le_max_left _ _
  have hmp : (0 : ℝ) < max (δ : ℝ) (b.center : ℝ) := hd.trans_le hm
  have hdist : |x-max (δ : ℝ) (b.center : ℝ)| ≤ |x-(b.center : ℝ)| := by
    rcases le_total (δ : ℝ) (b.center : ℝ) with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr hx),
        abs_of_nonneg (sub_nonneg.mpr (h.trans hx))]
      linarith
  dsimp [Contains, RatBall.invLower]
  push_cast
  rw [inv_sub_inv hp.ne' hmp.ne', abs_div, abs_mul,
    abs_of_pos hp, abs_of_pos hmp, abs_sub_comm]
  exact div_le_div₀ (by exact_mod_cast hb.radius_nonneg) (hdist.trans hb)
    (sq_pos_of_pos hd) (by nlinarith [mul_le_mul hx hm hd.le hp.le])

theorem Contains.inv {a : RatBall} {x : ℝ} (ha : a.Contains x) (hs : a.invSafe = true) :
    a.inv.Contains x⁻¹ := by
  have hs' : a.radius < |a.center| := of_decide_eq_true hs
  have hc : (0:ℝ) < |(a.center:ℝ)| := by exact_mod_cast lt_of_le_of_lt ha.radius_nonneg hs'
  have hr : (a.radius:ℝ) < |(a.center:ℝ)| := by exact_mod_cast hs'
  have hx : |(a.center:ℝ)|-(a.radius:ℝ) ≤ |x| := by
    have hh := abs_sub_abs_le_abs_sub (a.center:ℝ) x
    rw [abs_sub_comm] at hh
    unfold Contains at ha
    linarith [ha]
  have hxpos : 0 < |x| := lt_of_lt_of_le (sub_pos.mpr hr) hx
  unfold Contains
  simp only [RatBall.inv,Rat.cast_inv,Rat.cast_div,Rat.cast_mul,Rat.cast_sub,Rat.cast_abs]
  rw [inv_sub_inv (abs_pos.mp hxpos) (abs_pos.mp hc),abs_div,abs_mul,abs_sub_comm]
  apply (div_le_div₀ (by exact_mod_cast ha.radius_nonneg) ha (mul_pos hc (sub_pos.mpr hr)) ?_)
  nlinarith [mul_le_mul_of_nonneg_right hx hc.le]

/-- Centers tend to the specified real number and radii tend to zero. -/
def Converges (b : ℕ → RatBall) (x : ℝ) : Prop :=
  Tendsto (fun n => ((b n).center : ℝ)) atTop (𝓝 x) ∧
  Tendsto (fun n => ((b n).radius : ℝ)) atTop (𝓝 0)

theorem converges_point (q : ℚ) : Converges (fun _ => point q) q :=
  ⟨tendsto_const_nhds, by simp [RatBall.point]⟩

theorem Converges.add {b c : ℕ → RatBall} {x y : ℝ}
    (hb : Converges b x) (hc : Converges c y) : Converges (fun n => (b n).add (c n)) (x+y) := by
  constructor
  · simpa [RatBall.add] using hb.1.add hc.1
  · simpa [RatBall.add] using hb.2.add hc.2

theorem Converges.mul {b c : ℕ → RatBall} {x y : ℝ}
    (hb : Converges b x) (hc : Converges c y) : Converges (fun n => (b n).mul (c n)) (x*y) := by
  constructor
  · simpa [RatBall.mul] using hb.1.mul hc.1
  · simpa [RatBall.mul] using ((hb.1.abs.mul hc.2).add (hc.1.abs.mul hb.2)).add (hb.2.mul hc.2)

theorem Converges.pow {b : ℕ → RatBall} {x : ℝ} (hb : Converges b x) (k : ℕ) :
    Converges (fun n => (b n).pow k) (x^k) := by
  induction k with
  | zero => simpa [RatBall.pow] using converges_point 1
  | succ k ih => simpa only [RatBall.pow, pow_succ] using ih.mul hb

theorem Converges.invLower {b : ℕ → RatBall} {x : ℝ} (hb : Converges b x)
    {δ : ℚ} (hδ : 0 < δ) (hx : (δ : ℝ) ≤ x) : Converges (fun n => (b n).invLower δ) x⁻¹ := by
  have hxp : (0 : ℝ) < x := (Rat.cast_pos.mpr hδ).trans_le hx
  constructor
  · simpa [RatBall.invLower, max_eq_right hx] using
      (tendsto_const_nhds.max hb.1).inv₀ (show max (δ : ℝ) x ≠ 0 by rw [max_eq_right hx]; exact hxp.ne')
  · simpa [RatBall.invLower] using hb.2.div_const ((δ : ℝ)^2)

theorem Converges.neg {a : ℕ → RatBall} {x : ℝ} (ha : Converges a x) :
    Converges (fun k => (a k).neg) (-x) := by
  exact ⟨by simpa only [RatBall.neg,Rat.cast_neg] using ha.1.neg,ha.2⟩

theorem Converges.inv {a : ℕ → RatBall} {x : ℝ} (ha : Converges a x) (hx : x ≠ 0) :
    Converges (fun k => (a k).inv) x⁻¹ := by
  constructor
  · simpa only [RatBall.inv,Rat.cast_inv] using ha.1.inv₀ hx
  · have h := ha.2.div (ha.1.abs.mul (ha.1.abs.sub ha.2))
      (by simpa using mul_ne_zero (abs_ne_zero.mpr hx) (abs_ne_zero.mpr hx))
    change Tendsto (fun k => ((a k).radius:ℝ) / (|((a k).center:ℝ)| *
      (|((a k).center:ℝ)| - ((a k).radius:ℝ)))) atTop (𝓝 (0/(|x| *(|x|-0)))) at h
    simpa only [RatBall.inv,Rat.cast_div,Rat.cast_mul,Rat.cast_sub,Rat.cast_abs,zero_div] using h

theorem Converges.eventually_invSafe {a : ℕ → RatBall} {x : ℝ} (ha : Converges a x) (hx : x ≠ 0) :
    ∀ᶠ k in atTop, (a k).invSafe = true := by
  have h := (ha.1.abs.sub ha.2).eventually_const_lt (show (0:ℝ) < |x|-0 by simpa using abs_pos.mpr hx)
  filter_upwards [h] with k hk
  simp only [invSafe,decide_eq_true_eq]
  have : (a k).radius.cast < |((a k).center:ℝ)| := by linarith
  exact_mod_cast this

/-- Every stage is a certified enclosure, and its radius tends to zero. -/
structure Approximates (A : ℕ → RatBall) (x : ℝ) : Prop where
  contains : ∀ n, (A n).Contains x
  radius : Tendsto (fun n => ((A n).radius : ℝ)) atTop (𝓝 0)

theorem Approximates.center {A : ℕ → RatBall} {x : ℝ} (h : Approximates A x) :
    Tendsto (fun n => ((A n).center : ℝ)) atTop (𝓝 x) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h.radius
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact h.contains n

theorem Approximates.converges {A : ℕ → RatBall} {x : ℝ} (h : Approximates A x) :
    Converges A x := ⟨h.center, h.radius⟩

theorem approximates_point (q : ℚ) : Approximates (fun _ => point q) q :=
  ⟨fun _ => contains_point q, (converges_point q).2⟩

/-- A finite sum of certified enclosures. -/
def sum {ι : Type*} (s : Finset ι) (b : ι → RatBall) : RatBall :=
  ⟨∑ i ∈ s, (b i).center, ∑ i ∈ s, (b i).radius⟩

theorem Contains.sum {ι : Type*} {s : Finset ι} {b : ι → RatBall} {f : ι → ℝ}
    (h : ∀ i ∈ s, (b i).Contains (f i)) :
    (RatBall.sum s b).Contains (∑ i ∈ s, f i) := by
  simp only [Contains, RatBall.sum, Rat.cast_sum, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h)

namespace Approximates

variable {A B : ℕ → RatBall} {x y : ℝ}

theorem add (ha : Approximates A x) (hb : Approximates B y) :
    Approximates (fun n => (A n).add (B n)) (x + y) :=
  ⟨fun n => (ha.contains n).add (hb.contains n), (ha.converges.add hb.converges).2⟩

theorem neg (ha : Approximates A x) : Approximates (fun n => (A n).neg) (-x) :=
  ⟨fun n => (ha.contains n).neg, ha.radius⟩

theorem mul (ha : Approximates A x) (hb : Approximates B y) :
    Approximates (fun n => (A n).mul (B n)) (x * y) :=
  ⟨fun n => (ha.contains n).mul (hb.contains n), (ha.converges.mul hb.converges).2⟩

theorem pow (ha : Approximates A x) (k : ℕ) :
    Approximates (fun n => (A n).pow k) (x ^ k) :=
  ⟨fun n => (ha.contains n).pow k, (ha.converges.pow k).2⟩

theorem invLower (ha : Approximates A x) {δ : ℚ} (hδ : 0 < δ) (hx : (δ : ℝ) ≤ x) :
    Approximates (fun n => (A n).invLower δ) x⁻¹ :=
  ⟨fun n => (ha.contains n).invLower hδ hx, (ha.converges.invLower hδ hx).2⟩

theorem sum {ι : Type*} {s : Finset ι} {b : ι → ℕ → RatBall} {f : ι → ℝ}
    (h : ∀ i ∈ s, Approximates (b i) (f i)) :
    Approximates (fun n => RatBall.sum s (fun i => b i n)) (∑ i ∈ s, f i) := by
  refine ⟨fun n => Contains.sum (fun i hi => (h i hi).contains n), ?_⟩
  simpa [RatBall.sum] using tendsto_finsetSum s (fun i hi => (h i hi).radius)

/-- Refinement terminates for every positive rational tolerance. -/
theorem exists_radius_le (h : Approximates A x) {ε : ℚ} (hε : 0 < ε) :
    ∃ n, (A n).radius ≤ ε := by
  obtain ⟨n, hn⟩ := (h.radius.eventually_lt_const (Rat.cast_pos.mpr hε)).exists
  exact ⟨n, Rat.cast_le.mp hn.le⟩

/-- The center of the first enclosure meeting the requested tolerance. -/
noncomputable def evaluate (h : Approximates A x) (ε : ℚ) (hε : 0 < ε) : ℚ :=
  (A (Nat.find (h.exists_radius_le hε))).center

theorem evaluate_spec (h : Approximates A x) (ε : ℚ) (hε : 0 < ε) :
    |x - (h.evaluate ε hε : ℝ)| ≤ (ε : ℝ) :=
  (h.contains (Nat.find (h.exists_radius_le hε))).trans
    (Rat.cast_le.mpr (Nat.find_spec (h.exists_radius_le hε)))

end Approximates
end RatBall
