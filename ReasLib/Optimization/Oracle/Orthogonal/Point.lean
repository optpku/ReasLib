/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Oracle.Orthogonal.Flat
public import ReasLib.Optimization.Oracle.Orthogonal.Model
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A comparison point for a sequence of blocks

The recent directions control the component of the future displacement
along the new axis. This keeps both the norm and the value of the
translated comparison point small.
-/

@[expose] public section

noncomputable section

namespace ValueAdversary.Orthogonal

open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι] {m d k q B T : ℕ}

local notation "V" => EuclideanSpace ℝ ι

namespace Plan

variable (P : Plan m d)

/-- Euclidean norm, box width, and displacement along recent axes. -/
structure Near (w : Memory V P.r k) (q : ℕ) (z : V) : Prop where
  radius : ‖z‖ ≤ P.radius k
  spread : ∀ i, |z i| ≤ P.spread k / Real.sqrt q
  dot : ∀ j, j < m → |⟪w.v j,z⟫| ≤ P.err k j

theorem Near.dot_le {P : Plan m d} {w : Memory V P.r k} {z : V}
    (h : P.Near w q z) (hk : k ≤ d) {i : ℕ} (hi : i ≤ m) :
    |⟪w.v i,z⟫| ≤ P.err k i := by
  rcases hi.eq_or_lt with rfl|hl
  · refine (abs_real_inner_le_norm _ _).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) (w.small _)).trans
      (h.radius.trans (P.expire k hk))
  exact h.dot _ hl

private theorem push_dot {P : Plan m d} {w : Memory V P.r (k+1)}
    (hk : k < d) {u z : V} (hu : w.Free u) (h : P.Near (w.push hk hu) q z) :
    |⟪u,z⟫| ≤ P.err k 0 :=
  h.dot_le hk.le (Nat.zero_le _)

theorem shift_near {w : Memory V P.r (k+1)} (hk : k < d) {u z : V}
    (hu : w.Free u) (hv : ∀ i, |u i| ≤ 1 / Real.sqrt q) (h : P.Near (w.push hk hu) q z) :
    P.Near w q (z - P.step k • u) := by
  have hd := P.step_pos k
  constructor
  · rw [← sq_le_sq₀ (norm_nonneg _) (P.radius_pos _), norm_sub_sq_real,
      real_inner_smul_right, real_inner_comm u z, norm_smul, Real.norm_of_nonneg hd, hu.1, mul_one]
    have hr := pow_le_pow_left₀ (norm_nonneg _) h.radius 2
    have he := (abs_le.mp (push_dot hk hu h)).1
    linarith only [hr, P.reach k hk, mul_le_mul_of_nonneg_left he hd]
  · intro i
    rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hd]
    refine (add_le_add (h.spread _) (mul_le_mul_of_nonneg_left (hv _) hd)).trans ?_
    rw [← mul_div_assoc, mul_one, ← add_div]
    exact div_le_div_of_nonneg_right (P.width k hk) (Real.sqrt_nonneg _)
  · intro i hi
    rw [inner_sub_right, real_inner_smul_right, hu.2 _ hi, mul_zero, sub_zero]
    exact (h.dot_le hk.le (show i+1 ≤ m from hi)).trans (P.earlier k hk i hi)

theorem join_low {w : Memory V P.r (k+1)} (hk : k < d) {u z : V}
    (hu : w.Free u) (h : P.Near (w.push hk hu) q z) {g : V → ℝ} (hg : g z ≤ -P.gain) :
    P.join w u g (z - P.step k • u) ≤ -P.gain := by
  unfold join tilt
  rw [sub_add_cancel]
  refine max_le ?_ hg
  have he := (abs_le.mp (push_dot hk hu h)).2
  have hz : across u (z - P.step k • u) = across u z := by
    have h0 : across u u = 0 := by
      rw [across_apply, real_inner_self_eq_norm_sq, hu.1, one_pow, one_smul, sub_self]
    rw [map_sub, map_smul, h0, smul_zero, sub_zero]
  rw [← le_sub_iff_add_le']
  refine ciSup_le fun y => ?_
  rw [ray, hz, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu.1, one_pow,
    mul_one, le_sub_iff_add_le', ← add_assoc, ← w.symm]
  have ht := (w.norm 1 _).trans y.2
  have hb := (mul_nonneg (P.p_pos k).le (P.r.lo 0)).trans (P.lower k hk _ (norm_nonneg _) ht)
  refine le_trans ?_ (P.margin k hk _ (norm_nonneg _) ht)
  have ha := (real_inner_le_norm (w.A 1 (y : V)) (across u z)).trans
    (mul_le_mul_of_nonneg_left ((across_le hu.1 z).trans h.radius) (norm_nonneg _))
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ha (P.p_pos k).le))
    (mul_le_mul_of_nonneg_left (sub_le_sub he le_rfl) hb)

theorem terminal (w : Memory V P.r 0) {u : V} (hu : w.Free u)
    (hv : ∀ i, |u i| ≤ 1 / Real.sqrt q) :
    Fits w (P.h 0) (P.p 0) (fun x => ⟪u,x⟫) ∧ P.Near w q (-u) ∧ ⟪u,-u⟫ ≤ -P.gain := by
  rw [P.p0]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b _ _ _
    simp [inner_add_right, real_inner_smul_right]
  · intro x y
    rw [← inner_sub_right]
    simpa only [hu.1] using (le_abs_self _).trans (abs_real_inner_le_norm u (x-y))
  · intro x
    rw [← (w.free_fixed hu 0).2 x]
    refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
    rw [hu.1]
    exact le_add_of_nonneg_left (P.h_pos 0)
  · rw [norm_neg, hu.1]
    exact P.radius0
  · intro i
    rw [PiLp.neg_apply, abs_neg]
    exact (hv i).trans (div_le_div_of_nonneg_right P.spread0 (Real.sqrt_nonneg _))
  · intro i hi
    rw [inner_neg_right, hu.2 _ hi, neg_zero, abs_zero]
    exact P.err_pos _ _
  · rw [inner_neg_right, real_inner_self_eq_norm_sq, hu.1, one_pow]
    exact neg_le_neg P.gain_le

end Plan

end ValueAdversary.Orthogonal
