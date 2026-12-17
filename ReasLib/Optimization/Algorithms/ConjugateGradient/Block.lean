/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Algorithms.ConjugateGradient.Gradient
public import ReasLib.Optimization.Algorithms.ConjugateGradient.Direction

/-! # Finite-block accuracy of nonlinear conjugate gradients

The linearised gradient equation may have a uniform additive error on each step.
When the block contains a full dimension of steps, the final gradient has the same
order as this error. All comparison constants are independent of the block's start.
-/

public section

noncomputable section

open scoped RealInnerProductSpace

namespace NonlinearCG

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A block starting with a steepest descent direction and containing no internal restart.
The direction at the final endpoint is unrestricted. -/
structure Block (H : E →L[ℝ] E) (q L ε : ℝ) (n : ℕ) (g d : ℕ → E) (a : ℕ → ℝ) : Prop where
  start : d 0 = -g 0
  orth (i : ℕ) : i < n → ⟪g (i + 1), d i⟫ = 0
  dir (i : ℕ) : i + 1 < n → d (i + 1) = direction q (g i) (d i) (g (i + 1))
  growth (i : ℕ) : i < n → ‖g (i + 1)‖ ≤ L * ‖g i‖
  bounded (i : ℕ) : i < n → |a i| ≤ L
  error (i : ℕ) : i < n → ‖g (i + 1) - (g i + a i • H (d i))‖ ≤ ε

variable {q L m ε : ℝ} {H : E →L[ℝ] E} {n : ℕ} {g d : ℕ → E} {a : ℕ → ℝ}

theorem Block.descent (b : Block H q L ε n g d a) (i : ℕ) (hi : i < n) :
    ⟪g i, d i⟫ = -‖g i‖ ^ 2 := by
  induction i with
  | zero => rw [b.start, inner_neg_right, real_inner_self_eq_norm_sq]
  | succ i =>
    rw [b.dir i hi, direction, inner_add_right, inner_neg_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, b.orth i (by omega), mul_zero, add_zero]

theorem exists_block_direction_bound (H : E →L[ℝ] E) (hq : |q| ≤ 1) (hL : 0 ≤ L) (i : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {n : ℕ} {g d : ℕ → E} {a : ℕ → ℝ} {ε : ℝ},
      Block H q L ε n g d a → i < n → ‖d i‖ ≤ B * ‖g i‖ := by
  induction i with
  | zero =>
    refine ⟨1, zero_le_one, ?_⟩
    intro n g d a ε b _
    rw [b.start, norm_neg, one_mul]
  | succ i ih =>
    obtain ⟨B, hB, hb⟩ := ih
    refine ⟨1 + B * (L + 1), by positivity, ?_⟩
    intro n g d a ε b hi
    rw [b.dir i hi]
    exact direction_le hB hq (b.growth i (by omega)) (hb b (by omega))

/-- Compare the nonlinear and quadratic trajectories until the last gradient of the block. -/
theorem exists_block_comparison (hm : 0 < m) (hp : ∀ z, m * ‖z‖ ^ 2 ≤ ⟪H z, z⟫)
    (hq : |q| ≤ 1) (hL : 1 / m ≤ L) (hH : 1 + ‖H‖ / m ≤ L) (i : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} {g d G D : ℕ → E} {a : ℕ → ℝ} {ε : ℝ}, 0 ≤ ε →
      Block H q L ε n g d a → Quadratic H q G D → G 0 = g 0 → i ≤ n →
        ‖g i - G i‖ ≤ C * ε ∧ (i < n → ‖d i - D i‖ ≤ C * ε) := by
  have hl : 0 ≤ L := le_trans (by positivity) hL
  induction i with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    intro n g d G D a ε _ b Q h0 _
    simp [b.start, Q.start, h0]
  | succ i ih =>
    obtain ⟨C, hC, hc⟩ := ih
    obtain ⟨B, hB, hb⟩ := exists_block_direction_bound H hq hl i
    obtain ⟨F, hF, hf⟩ := exists_gradient_bound hm hp hL hC
    obtain ⟨K, hK, hk⟩ := exists_direction_bound (E := E) hl hq hB hC hF
    refine ⟨max F K, le_max_of_le_left hF, ?_⟩
    intro n g d G D a ε hε b Q h0 hi
    have ilt : i < n := hi
    obtain ⟨eg, hd⟩ := hc hε b Q h0 ilt.le
    have ed := hd ilt
    have hD := Q.descent hm hp i
    have ey : ‖g (i + 1) - G (i + 1)‖ ≤ F * ε := by
      rw [Q.grad]
      exact hf hε (b.descent i ilt) hD (b.orth i ilt) (b.bounded i ilt) (b.error i ilt) eg ed
    refine ⟨ey.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε), fun hin => ?_⟩
    have hyg : ‖G (i + 1)‖ ≤ L * ‖G i‖ := by
      rw [Q.grad]
      exact (quadratic_gradient_le hm hp hD).trans
        (mul_le_mul_of_nonneg_right hH (norm_nonneg _))
    rw [b.dir i hin, Q.dir]
    exact (hk hε (hb b ilt) (b.growth i ilt) hyg eg ed ey).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hε)

/-- A full block reduces the gradient norm to the size of the local model errors. -/
theorem exists_endpoint_bound [Module.Finite ℝ E]
    (hm : 0 < m) (hp : ∀ z, m * ‖z‖ ^ 2 ≤ ⟪H z, z⟫)
    (hs : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫)
    (hq : |q| ≤ 1) (hL : 1 / m ≤ L) (hH : 1 + ‖H‖ / m ≤ L)
    (hn : Module.finrank ℝ E ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {g d : ℕ → E} {a : ℕ → ℝ} {ε : ℝ}, 0 ≤ ε →
      Block H q L ε n g d a → ‖g n‖ ≤ C * ε := by
  obtain ⟨C, hC, hc⟩ := exists_block_comparison hm hp hq hL hH n
  refine ⟨C, hC, ?_⟩
  intro g d a ε hε b
  obtain ⟨G, D, Q, h0⟩ := exists_quadratic H q (g 0)
  have h := (hc hε b Q h0 le_rfl).1
  rwa [Q.terminates hm hp hs hn, sub_zero] at h

end NonlinearCG

end
