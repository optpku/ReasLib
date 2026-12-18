/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Oracle.Orthogonal.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A convex upper bound pinned at finitely many centers

Taking the supremum over the possible convex functions keeps both the
Lipschitz constant and every pointwise bound. In particular no explicit
description of a dual unit ball is needed.
-/

@[expose] public section

noncomputable section

namespace ValueAdversary.Orthogonal.Centers

open scoped RealInnerProductSpace

variable {d k j : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Fits (w : Trace E d k) (L : ℝ) (f : E → ℝ) : Prop where
  convex : ConvexOn ℝ Set.univ f
  lip : ∀ x y, f x - f y ≤ L * ‖x-y‖
  cap : ∀ j, j ≤ 7 → f (w.c j) ≤ H (k+j)

theorem Fits.bound {w : Trace E d k} {L : ℝ} {f : E → ℝ} (h : Fits w L f) (x : E) :
    f x ≤ H k + L * ‖x‖ := by
  have hc := h.cap 0 (by decide)
  rw [w.zero, Nat.add_zero] at hc
  have hl := h.lip x 0
  rw [sub_zero] at hl
  linarith only [hc,hl]

namespace Trace

variable (w : Trace E d (k+1)) {u : E}

abbrev Family := {f : E → ℝ // Fits w (p k) f}

instance : Nonempty w.Family := by
  refine ⟨⟨fun _ => 0, ?_, ?_, ?_⟩⟩
  · exact convexOn_const _ convex_univ
  · intro x y
    rw [sub_zero]
    exact mul_nonneg (p_pos k).le (norm_nonneg _)
  · intro i _
    exact H_pos _

def reply (x : E) := ⨆ f : w.Family, f.val x

theorem below (f : w.Family) (x : E) : f.val x ≤ w.reply x :=
  le_ciSup (f := fun g : w.Family => g.val x)
    ⟨_, fun _ ⟨g,h⟩ => h.ge.trans (g.property.bound x)⟩ f

theorem reply_fits : Fits w (p k) w.reply where
  convex := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a t ha ht hat
    refine ciSup_le fun f => ?_
    refine (f.property.convex.2 (Set.mem_univ x) (Set.mem_univ y) ha ht hat).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_left (w.below f x) ha)
      (mul_le_mul_of_nonneg_left (w.below f y) ht)
  lip x y := by
    rw [sub_le_iff_le_add]
    refine ciSup_le fun f => ?_
    exact (sub_le_iff_le_add.mp (f.property.lip x y)).trans (add_le_add le_rfl (w.below f y))
  cap j hj := ciSup_le fun f => f.property.cap j hj

theorem translate_fits (hk : k < d) (hu : w.Free u) {g : E → ℝ}
    (hg : Fits (w.push hk hu) (p k) g) :
    Fits w (p k) (fun x => g (x + s (k+1) • u)) where
  convex := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a t ha ht hat
    dsimp only
    rw [show a • x + t • y + s (k+1) • u =
        a • (x + s (k+1) • u) + t • (y + s (k+1) • u) by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hat, one_smul]]
    exact hg.convex.2 (Set.mem_univ _) (Set.mem_univ _) ha ht hat
  lip x y := by
    simpa only [add_sub_add_right_eq_sub] using hg.lip (x + s (k+1) • u) (y + s (k+1) • u)
  cap i hi := by
    rw [show k+1+i = k+(i+1) by omega]
    change g (w.next u (i+1)) ≤ H (k+(i+1))
    rcases hi.eq_or_lt with rfl|hi
    · exact (hg.bound _).trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (w.cost_next hu) (p_pos k).le)).trans (height k))
    exact hg.cap (i+1) hi

end Trace

end ValueAdversary.Orthogonal.Centers
