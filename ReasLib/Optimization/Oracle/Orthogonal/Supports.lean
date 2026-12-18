/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Oracle.Orthogonal.Axis
public import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Supporting planes with direction-dependent slopes

At a query orthogonal to u, the tilted term reduces to an expression
independent of u. The translated continuation also lies below that
expression. Each supporting plane can be tilted by a different amount.
If its projection onto the active directions is small, it does not need
as much tilt to keep its value low at the final comparison point.
-/

@[expose] public section

noncomputable section

namespace ValueAdversary.Orthogonal

open scoped RealInnerProductSpace

variable {m d : ℕ} {r : Rule m d} {k : ℕ}

/-- Parameters indexed by the remaining number of translations.
The terminal stage has index zero and uses a linear function. -/
structure Plan (m d : ℕ) where
  r : Rule m d
  p : ℕ → ℝ
  h : ℕ → ℝ
  b : ℕ → ℝ → ℝ
  loss : ℝ
  certified : r.Certified loss
  step : ℕ → ℝ
  radius : ℕ → ℝ
  spread : ℕ → ℝ
  err : ℕ → ℕ → ℝ
  gain : ℝ
  gain_pos : 0 < gain
  gain_le : gain ≤ 1
  p0 : p 0 = 1
  p_pos : ∀ k, 0 < p k
  h_pos : ∀ k, 0 ≤ h k
  lower : ∀ k, k < d → ∀ t : ℝ, 0 ≤ t → t ≤ 1 → p k * r.θ 0 ≤ b k t
  step_pos : ∀ k, 0 ≤ step k
  radius0 : 1 ≤ radius 0
  radius_pos : ∀ k, 0 ≤ radius k
  spread0 : 1 ≤ spread 0
  spread_pos : ∀ k, 0 < spread k
  err_pos : ∀ k i, 0 ≤ err k i
  budget : ∀ k, k < d → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    p k ^ 2 * (r.η ^ 2 - loss * t ^ 2) + (b k t)^2 ≤ (p (k+1))^2
  height : ∀ k, k < d → h k + p k * (r.θ 0 * step k) ≤ h (k+1)
  reach : ∀ k, k < d → radius k ^ 2 + 2 * step k * err k 0 + step k ^ 2 ≤
    radius (k+1) ^ 2
  width : ∀ k, k < d → spread k + step k ≤ spread (k+1)
  earlier : ∀ k, k < d → ∀ i, i < m → err k (i+1) ≤ err (k+1) i
  expire : ∀ k, k ≤ d → radius k ≤ err k m
  margin : ∀ k, k < d → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    h (k+1) + p k * (t * radius k) + b k t * (err k 0 - step k) ≤ -gain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Convexity, a global slope bound, and a potentially anisotropic cap. -/
structure Fits (w : Memory E r k) (h p : ℝ) (f : E → ℝ) : Prop where
  convex : ConvexOn ℝ Set.univ f
  lip : ∀ x y, f x - f y ≤ p * ‖x-y‖
  cap : ∀ x, f x ≤ h + p * ‖w.A 0 x‖

private theorem pair_bound {a b p t z R : ℝ} (hp : 0 ≤ p) (hR : 0 ≤ R)
    (hab : a^2 + b^2 ≤ p^2) (htz : t^2 + z^2 = R^2) :
    a*t + b*z ≤ p*R := by
  have sq := mul_le_mul_of_nonneg_right hab (sq_nonneg R)
  rw [← htz] at sq
  by_contra! h
  have he := pow_lt_pow_left₀ h (mul_nonneg hp hR) (by decide : (2:ℕ) ≠ 0)
  rw [mul_pow, ← htz] at he
  nlinarith [sq_nonneg (a*z-b*t)]

namespace Plan

variable (P : Plan m d) (w : Memory E P.r (k+1)) {u : E}

/-- Common answer for all choices of a new direction perpendicular to the query. -/
def reply (x : E) : ℝ := P.h (k+1) + P.p k * ‖w.A 1 x‖

abbrev Directions (E : Type*) [NormedAddCommGroup E] := {y : E // ‖y‖ ≤ 1}

instance : Nonempty (Directions E) := ⟨⟨0, by simp⟩⟩

theorem unit_support (x : E) : ∃ y : Directions E, ⟪(y : E),x⟫ = ‖x‖ := by
  by_cases h : x = 0
  · exact ⟨⟨0, by simp⟩, by simp [h]⟩
  have hp := norm_pos_iff.mpr h
  refine ⟨⟨‖x‖⁻¹ • x, ?_⟩, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hp.ne']
  · change ⟪‖x‖⁻¹ • x, x⟫ = _
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hp.ne']

def ray (u : E) (y : Directions E) (x : E) : ℝ :=
  P.p k * ⟪(y : E),w.A 1 (across u x)⟫ + P.b k ‖w.A 1 (y : E)‖ * ⟪u,x⟫

def tilt (u x : E) : ℝ := P.h (k+1) + ⨆ y : Directions E, P.ray w u y x

def join (u : E) (g : E → ℝ) (x : E) : ℝ :=
  max (P.tilt w u x) (g (x + P.step k • u))

theorem slope_le (hk : k < d) : P.p k * P.r.η ≤ P.p (k+1) := by
  rw [← sq_le_sq₀ (mul_nonneg (P.p_pos k).le (zero_le_one.trans P.r.one_le))
    (P.p_pos _).le, mul_pow]
  linarith only [P.budget k hk 0 le_rfl zero_le_one, sq_nonneg (P.b k 0)]

theorem monotone (hk : k < d) : P.p k ≤ P.p (k+1) :=
  (le_mul_of_one_le_right (P.p_pos _).le P.r.one_le).trans (P.slope_le hk)

theorem ray_le (hk : k < d) (hu : w.Free u) (y : Directions E) (x : E) :
    P.ray w u y x ≤ P.p (k+1) * ‖w.A 0 x‖ := by
  obtain ⟨z,hz,hc⟩ := w.lift P.certified 0 (y : E)
  have hs := P.budget k hk ‖w.A 1 (y:E)‖ (norm_nonneg _) ((w.norm _ _).trans y.2)
  have hb : (P.p k * ‖z‖)^2 + (P.b k ‖w.A 1 (y:E)‖)^2 ≤ (P.p (k+1))^2 := by
    have ht : ‖z‖^2 ≤ P.r.η^2 - P.loss * ‖w.A 1 (y:E)‖^2 := by
      linarith only [hc, mul_le_of_le_one_right (sq_nonneg P.r.η)
        (pow_le_one₀ (norm_nonneg _) y.2 (n := 2))]
    rw [mul_pow]
    exact (add_le_add_left (mul_le_mul_of_nonneg_left ht (sq_nonneg _)) _).trans hs
  have ha : w.A 0 (across u x) = across u (w.A 0 x) := by
    rw [across_apply, across_apply, map_sub, map_smul, (w.free_fixed hu 0).1,
      (w.free_fixed hu 0).2]
  have h := axis_split hu.1 (w.A 0 x)
  rw [← ha, (w.free_fixed hu 0).2] at h
  refine le_trans ?_ (pair_bound (P.p_pos _).le (norm_nonneg _) hb h)
  rw [ray, ← w.symm, ← hz, w.symm, mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (P.p_pos k).le) le_rfl

theorem ray_le_sup (hk : k < d) (hu : w.Free u) (y : Directions E) (x : E) :
    P.ray w u y x ≤ ⨆ t : Directions E, P.ray w u t x :=
  le_ciSup (f := fun t => P.ray w u t x) ⟨_, fun _ ⟨a, ha⟩ => ha.ge.trans (P.ray_le w hk hu a x)⟩ y

theorem tilt_fits (hk : k < d) (hu : w.Free u) :
    Fits w (P.h (k+1)) (P.p (k+1)) (P.tilt w u) where
  convex := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a c ha hc hac
    simp only [tilt, smul_eq_mul]
    rw [← le_sub_iff_add_le']
    refine ciSup_le fun t => ?_
    have hlin : P.ray w u t (a • x + c • y) = a * P.ray w u t x + c * P.ray w u t y := by
      simp only [ray, map_add, map_smul, inner_add_right, real_inner_smul_right]
      ring
    rw [hlin]
    linarith only [mul_le_mul_of_nonneg_left (P.ray_le_sup w hk hu t x) ha,
      mul_le_mul_of_nonneg_left (P.ray_le_sup w hk hu t y) hc,
      congrArg (fun s => s * P.h (k+1)) hac]
  lip x y := by
    simp only [tilt, add_sub_add_left_eq_sub, sub_le_iff_le_add]
    refine ciSup_le fun t => ?_
    have he : P.ray w u t x - P.ray w u t y = P.ray w u t (x-y) := by
      simp only [ray, map_sub, inner_sub_right]
      ring
    have hz := (P.ray_le w hk hu t (x-y)).trans
      (mul_le_mul_of_nonneg_left (w.norm 0 _) (P.p_pos _).le)
    exact (sub_le_iff_le_add.mp (he.le.trans hz)).trans (add_le_add le_rfl (P.ray_le_sup w hk hu t y))
  cap x := add_le_add le_rfl (ciSup_le fun y => P.ray_le w hk hu y x)

theorem tilt_lower (hk : k < d) (hu : w.Free u) {x : E} (hx : 0 ≤ ⟪u,x⟫) :
    P.reply w (across u x) + P.p k * P.r.θ 0 * ⟪u,x⟫ ≤ P.tilt w u x := by
  obtain ⟨y,hy⟩ := unit_support (w.A 1 (across u x))
  rw [tilt, reply, add_assoc]
  refine add_le_add le_rfl (le_trans ?_ (P.ray_le_sup w hk hu y x))
  rw [ray, hy]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (P.lower k hk _
    (norm_nonneg _) ((w.norm 1 _).trans y.2)) hx)

theorem tilt_reply (hk : k < d) (hu : w.Free u) {x : E} (hx : ⟪u,x⟫ = 0) :
    P.tilt w u x = P.reply w x := by
  apply le_antisymm
  · refine add_le_add le_rfl (ciSup_le fun y => ?_)
    rw [ray, hx, mul_zero, add_zero, across_eq hx]
    exact mul_le_mul_of_nonneg_left ((real_inner_le_norm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) y.2)) (P.p_pos _).le
  · simpa only [across_eq hx, hx, mul_zero, add_zero] using P.tilt_lower w hk hu hx.ge

end Plan

end ValueAdversary.Orthogonal
