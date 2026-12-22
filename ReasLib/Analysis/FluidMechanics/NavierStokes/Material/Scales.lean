/-
Source: https://github.com/openai/math
-/

/- Adapted from openai/math, lean/OAI/MathematicalPhysics/NavierStokes/Material/Scales.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
import ReasLib.Analysis.FluidMechanics.NavierStokes.Material.Model
import ReasLib.Analysis.FluidMechanics.NavierStokes.Support.MathematicalPhysics.AlternatingFlow.Scales

namespace OAI

open OAI.AlternatingNS.Scales renaming s → scale, K → width, ε → epsilon

namespace Alternating.Memory
open scoped BigOperators
open Finset

theorem ratio_lower (n : ℕ) : 128 * (n + 1) ≤ 2 ^ (2 * n + 7) := by
  calc
    128 * (n + 1) ≤ 128 * 2 ^ n := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt n.lt_two_pow_self)
    _ = 2 ^ (n + 7) := by rw [pow_add]; norm_num; omega
    _ ≤ 2 ^ (2 * n + 7) := Nat.pow_le_pow_right (by decide) (by omega)

theorem twice_scale_le_succ (N n : ℕ) : 2 * scale N n ≤ scale N (n + 1) := by
  rw [AlternatingNS.Scales.s_succ]
  exact Nat.mul_le_mul_right _ (by have := ratio_lower n; omega)

theorem old_block_gap (N : ℕ) {j n : ℕ} (h : j < n) :
    scale N j + 1 + 2 * width N j < scale N n :=
  (AlternatingNS.Scales.scale_gap N j).trans_le ((AlternatingNS.Scales.strictMono_s N).monotone (by omega))

theorem epsilon_succ_le {b : ℕ} (hb : 2 ≤ b) (N n : ℕ) :
    epsilon b N (n + 1) ≤ epsilon b N n * (b : ℝ)⁻¹ := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hbase : (b : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb1
  have h := pow_le_pow_of_le_one (by positivity : 0 ≤ (b : ℝ)⁻¹) hbase
    (Nat.succ_le_of_lt (AlternatingNS.Scales.strictMono_s N (Nat.lt_succ_self n)))
  simpa only [AlternatingNS.Scales.ε_eq_inv_pow, pow_succ] using h

theorem epsilon_succ_half {b : ℕ} (hb : 2 ≤ b) (N n : ℕ) :
    2 * epsilon b N (n + 1) ≤ epsilon b N n := by
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hinv : (b : ℝ)⁻¹ ≤ 1 / 2 := by
    simpa using (inv_anti₀ (by norm_num : (0 : ℝ) < 2) hb')
  have h := (epsilon_succ_le hb N n).trans
    (mul_le_mul_of_nonneg_left hinv (AlternatingNS.Scales.ε_nonneg b N n (by omega)))
  linarith

theorem epsilon_sum_range {b : ℕ} (hb : 2 ≤ b) (N n : ℕ) :
    ∑ j ∈ range n, epsilon b N j ≤ 2 * epsilon b N 0 - 2 * epsilon b N n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have := epsilon_succ_half hb N n
    linarith

theorem epsilon_sum_range_le {b : ℕ} (hb : 2 ≤ b) (N n : ℕ) :
    ∑ j ∈ range n, epsilon b N j ≤ 2 * epsilon b N 0 := by
  have := epsilon_sum_range hb N n
  have := AlternatingNS.Scales.ε_pos b N n (by omega)
  linarith

theorem epsilon_tsum_small {b : ℕ} (hb : 4 ≤ b) (N : ℕ) :
    ∑' n, epsilon b N n < 1 / 4 :=
  (AlternatingNS.Scales.total_memory_le b N (by omega)).trans_lt
    (AlternatingNS.Scales.initial_memory_small b N hb)

theorem weighted_epsilon_bounded {b : ℕ} (hb : 2 ≤ b) (N J : ℕ) :
    ∃ C : ℝ, ∀ n : ℕ, ((n : ℝ) + 3) ^ J * epsilon b N n ≤ C := by
  refine ⟨∑' n : ℕ, ((n : ℝ) + 3) ^ J * epsilon b N n, ?_⟩
  intro n
  apply (AlternatingNS.Scales.summable_add_weighted_ε b N J hb 3 (by norm_num)).le_tsum n
  intro i _hi
  exact mul_nonneg (by positivity) (AlternatingNS.Scales.ε_nonneg b N i (by omega))

end Alternating.Memory

namespace Alternating.Memory
open scoped BigOperators

noncomputable def slotMajorant (b N r n : ℕ) : ℝ :=
  epsilon b N n +
    epsilon b N (n + 1) * (b : ℝ) ^ ((r + 1) * (scale N n + 1 + width N n))

theorem slotMajorant_nonneg {b : ℕ} (hb : 2 ≤ b) (N r n : ℕ) :
    0 ≤ slotMajorant b N r n := by
  unfold slotMajorant
  exact add_nonneg (AlternatingNS.Scales.ε_nonneg b N n (by omega))
    (mul_nonneg (AlternatingNS.Scales.ε_nonneg b N (n + 1) (by omega)) (by positivity))

theorem slotMajorant_tail {b : ℕ} (hb : 2 ≤ b) (N r n : ℕ) (hn : r ≤ n) :
    slotMajorant b N r n ≤ 2 * epsilon b N n := by
  have := AlternatingNS.Scales.derivative_cost_bound b N r n hb hn
  dsimp [slotMajorant]
  linarith

theorem weighted_slotMajorant_bounded {b : ℕ} (hb : 2 ≤ b) (N r J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, ((n : ℝ) + 3) ^ J * slotMajorant b N r n ≤ C := by
  obtain ⟨B, hB⟩ := weighted_epsilon_bounded hb N J
  have hB0 : 0 ≤ B :=
    (mul_nonneg (by positivity) (AlternatingNS.Scales.ε_nonneg b N 0 (by omega))).trans (hB 0)
  let A := ∑ n ∈ Finset.range r, ((n : ℝ) + 3) ^ J * slotMajorant b N r n
  have hA : 0 ≤ A := Finset.sum_nonneg fun n _ =>
    mul_nonneg (by positivity) (slotMajorant_nonneg hb N r n)
  refine ⟨A + 2 * B, by positivity, fun n => ?_⟩
  by_cases hn : r ≤ n
  · have hn' := mul_le_mul_of_nonneg_left (slotMajorant_tail hb N r n hn)
      (by positivity : 0 ≤ ((n : ℝ) + 3) ^ J)
    have hnB := hB n
    nlinarith
  · have hsum : ((n : ℝ) + 3) ^ J * slotMajorant b N r n ≤ A := by
      change _ ≤ ∑ j ∈ Finset.range r, ((j : ℝ) + 3) ^ J * slotMajorant b N r j
      apply Finset.single_le_sum (f := fun j : ℕ => ((j : ℝ) + 3) ^ J * slotMajorant b N r j)
      · intro j _
        exact mul_nonneg (by positivity) (slotMajorant_nonneg hb N r j)
      · exact Finset.mem_range.2 (by omega)
    linarith

end Alternating.Memory

end OAI
