/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Oracle.Orthogonal.Supports
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuing a convex oracle after a block of responses
-/

@[expose] public section

noncomputable section

namespace ValueAdversary.Orthogonal

open scoped RealInnerProductSpace

variable {m d k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Plan

variable (P : Plan m d) (w : Memory E P.r (k+1)) {u : E}

private theorem push_cap (hk : k < d) (hu : w.Free u) (x : E) :
    ‖(w.push hk hu).A 0 x‖ ≤ P.r.η * ‖w.A 0 x‖ := by
  have hi := zero_le_one.trans P.r.one_le
  have hm : P.r.θ 0 ≤ P.r.η := (P.r.hi _).trans P.r.one_le
  change ‖update (w.A 1) u (P.r.θ 0) x‖ ≤ _
  have hz : w.A 0 (across u x) = across u (w.A 0 x) := by
    rw [across_apply, across_apply, map_sub, map_smul, (w.free_fixed hu 0).1,
      (w.free_fixed hu 0).2]
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
    update_sq hu.1 (w.free_fixed hu _).2, ← axis_split hu.1 (w.A 0 x),
    ← hz, (w.free_fixed hu 0).2, mul_add]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (P.r.lo _) hm _) (sq_nonneg _))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (w.growth 0 _) _

variable {g : E → ℝ}

theorem join_fits (hk : k < d) (hu : w.Free u)
    (hg : Fits (w.push hk hu) (P.h k) (P.p k) g) :
    Fits w (P.h (k+1)) (P.p (k+1)) (P.join w u g) := by
  have ht := P.tilt_fits w hk hu
  have hd := P.step_pos k
  have hδ := P.r.lo 0
  constructor
  · apply ht.convex.sup (g := fun x => g (x + P.step k • u))
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    dsimp only
    rw [show a • x + b • y + P.step k • u =
        a • (x + P.step k • u) + b • (y + P.step k • u) by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]]
    exact hg.convex.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  · intro x y
    unfold join
    rw [sub_le_iff_le_add]
    apply max_le
    · exact (sub_le_iff_le_add.mp (ht.lip x y)).trans (add_le_add le_rfl (le_max_left _ _))
    have h := hg.lip (x + P.step k • u) (y + P.step k • u)
    rw [add_sub_add_right_eq_sub] at h
    exact (sub_le_iff_le_add.mp (h.trans (mul_le_mul_of_nonneg_right
      (P.monotone hk) (norm_nonneg _)))).trans (add_le_add le_rfl (le_max_right _ _))
  · intro x
    refine max_le (ht.cap _) ((hg.cap _).trans ?_)
    have hshift : ‖(w.push hk hu).A 0 (P.step k • u)‖ = P.r.θ 0 * P.step k := by
      change ‖update (w.A 1) u (P.r.θ 0) (P.step k • u)‖ = _
      have h := update_shift hu.1 (w.A 1) (P.r.θ 0) (P.step k) (inner_zero_right _)
      rw [zero_add, map_zero, zero_add] at h
      rw [h, norm_smul, hu.1, mul_one, Real.norm_of_nonneg (by positivity)]
    rw [map_add]
    have hz := norm_add_le ((w.push hk hu).A 0 x) ((w.push hk hu).A 0 (P.step k • u))
    rw [hshift] at hz
    have hq := P.slope_le hk
    linarith only [P.height k hk, mul_le_mul_of_nonneg_left (hz.trans
      (add_le_add (P.push_cap w hk hu x) le_rfl)) (P.p_pos k).le,
      mul_le_mul_of_nonneg_right hq (norm_nonneg (w.A 0 x))]

/-- The last query can be on either side of the orthogonal subspace.
Choose the sign of the axis so that the tilt increases at that point. -/
theorem join_last (hk : k < d) (hu : w.Free u)
    (hg : Fits (w.push hk hu) (P.h k) (P.p k) g) {x : E} (hx : 0 ≤ ⟪u,x⟫) :
    P.join w u g x = P.tilt w u x := by
  have hd := P.step_pos k
  have hδ := P.r.lo 0
  unfold join
  refine max_eq_left ((hg.cap _).trans (le_trans ?_ (P.tilt_lower w hk hu hx)))
  change P.h k + P.p k * ‖update (w.A 1) u (P.r.θ 0) (x + P.step k • u)‖ ≤ _
  have hh : x + P.step k • u = across u x + (⟪u,x⟫ + P.step k) • u := by
    rw [across_apply, add_smul, ← add_assoc, sub_add_cancel]
  rw [hh, update_shift hu.1 _ _ _ (along_zero hu.1 x)]
  have he := norm_add_le (w.A 1 (across u x)) ((P.r.θ 0 * (⟪u,x⟫ + P.step k)) • u)
  rw [norm_smul, hu.1, mul_one, Real.norm_of_nonneg (mul_nonneg hδ (add_nonneg hx hd))] at he
  unfold reply
  linarith only [P.height k hk, mul_le_mul_of_nonneg_left he (P.p_pos k).le]

theorem join_reply (hk : k < d) (hu : w.Free u)
    (hg : Fits (w.push hk hu) (P.h k) (P.p k) g) {x : E} (hx : ⟪u,x⟫ = 0) :
    P.join w u g x = P.reply w x := by
  rw [P.join_last w hk hu hg hx.ge, P.tilt_reply w hk hu hx]

end Plan

end ValueAdversary.Orthogonal
