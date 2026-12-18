/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Algorithms.AcceleratedCubic.TurnScalar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# When the original accelerated cubic energy cannot increase
-/

@[expose] public section

noncomputable section

namespace AcceleratedCubic.Turn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {o v w : E} {L β X : ℝ}

open scoped RealInnerProductSpace
open CubicGrowth

/-- The dual change is moderate compared with either endpoint, or
the two primal radii make an angle with cosine at least 0.043.
No division by a radius is needed at the origin. -/
def Allowed (o v w : E) : Prop :=
  let d := ‖momentum o v - momentum o w‖
  9*d ≤ 16*‖v-o‖^2 ∨ d ≤ ‖w-o‖^2 ∨
    0.043 * ‖v-o‖ * ‖w-o‖ ≤ ⟪v-o,w-o⟫

theorem norm_momentum (o v : E) : ‖momentum o v‖ = ‖v-o‖^2 := by
  rw [momentum,norm_smul,Real.norm_of_nonneg (norm_nonneg _),sq]

/-- In particular it suffices that the new increment has nonnegative
inner product with the preceding sum. -/
theorem of_pairing (h : ⟪momentum o v, momentum o v - momentum o w⟫ ≤ 0) :
    Allowed o v w := by
  refine Or.inr (Or.inl ?_)
  rw [← norm_momentum]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sub_sq_real]
  rw [inner_sub_right,real_inner_self_eq_norm_sq] at h
  linarith only [h,sq_nonneg ‖momentum o v‖]

theorem decrease (hL : 0 ≤ L) (hβ : 0 ≤ β) (hu : β ≤ 1) (ha : Allowed o v w)
    (h : ∀ z, X ≤ L * (remainderAt o w z - remainderAt o v z + β * ‖z-v‖^3)) :
    X ≤ 0 := by
  have hi : ‖momentum o v - momentum o w‖^2 =
      ‖v-o‖^4+‖w-o‖^4-2*‖v-o‖*‖w-o‖*⟪v-o,w-o⟫ := by
    rw [norm_sub_sq_real,norm_momentum,norm_momentum,momentum,momentum,
      real_inner_smul_left,real_inner_smul_right]
    ring
  obtain ⟨t,ht,hc⟩ := scalar (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (abs_real_inner_le_norm _ _) hi ha
  have hd : remainderAt o w v = ‖v-o‖^3+2*‖w-o‖^3-3*‖w-o‖*⟪v-o,w-o⟫ := by
    unfold remainderAt
    rw [← sub_sub_sub_cancel_right v w o,inner_sub_right,real_inner_self_eq_norm_sq,
      real_inner_comm (w-o)]
    ring
  exact (probe hL hβ h ht).trans (mul_nonpos_of_nonneg_of_nonpos hL
    (by linarith only [hc,hd,mul_le_mul_of_nonneg_right hu (pow_nonneg ht 3)]))

/-- The weighted gradients need not be mutually acute. Only the
direction of the accumulated gradient relative to its update matters. -/
theorem of_gradient {a : ℝ} {g : E} (ha : 0 ≤ a) (hl : 0 < L)
    (he : a • g = L • (momentum o v - momentum o w))
    (hg : ⟪momentum o v,g⟫ ≤ 0) : Allowed o v w := by
  apply of_pairing
  have h := congrArg (fun d => ⟪momentum o v,d⟫) he
  simp only [real_inner_smul_right] at h
  exact nonpos_of_mul_nonpos_right
    (h ▸ (mul_nonpos_of_nonneg_of_nonpos ha hg)) hl

/-- Nonnegative pairings of an entire sequence imply the test for
every partial sum. The first vector in the sum occurs at index two. -/
theorem of_acute {m g : ℕ → E} {a : ℕ → ℝ} {k : ℕ}
    (h0 : m 1 = o) (hl : 0 < L)
    (hp : ∀ i, 1 ≤ i → 0 ≤ a i)
    (hu : ∀ i, 1 ≤ i → a i • g (i+1) = L • (momentum o (m i) - momentum o (m (i+1))))
    (hc : ∀ i, 2 ≤ i → i ≤ k → 0 ≤ ⟪g i,g (k+1)⟫)
    (hk : 1 ≤ k) : Allowed o (m k) (m (k+1)) := by
  apply of_gradient (hp k hk) hl (hu k hk)
  suffices ht : ∀ i, 1 ≤ i → i ≤ k → ⟪momentum o (m i), g (k+1)⟫ ≤ 0 from ht _ hk le_rfl
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => simp [h0,momentum]
  | succ i hi ih =>
    intro hik
    have h := congrArg (fun d => ⟪d,g (k+1)⟫) (hu i hi)
    simp only [real_inner_smul_left,inner_sub_left] at h
    have hm := mul_nonneg (hp i hi) (hc (i+1) (by omega) hik)
    have hh := mul_nonpos_of_nonneg_of_nonpos hl.le (ih (by omega))
    apply nonpos_of_mul_nonpos_right _ hl
    linarith only [h,hm,hh]

end AcceleratedCubic.Turn
