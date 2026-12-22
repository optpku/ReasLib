/-
Source: https://github.com/openai/math
-/

/- Adapted from openai/math, lean/OAI/MathematicalPhysics/NavierStokes/Material/Decoder.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
import ReasLib.Analysis.FluidMechanics.NavierStokes.Material.History
import ReasLib.Analysis.FluidMechanics.NavierStokes.Support.MathematicalPhysics.AlternatingFlow.Profiles

namespace OAI

open OAI.AlternatingNS.Scales renaming s → scale, K → width, ε → epsilon

namespace Alternating.Memory
open scoped Topology

theorem periodicDecoder_on_unit {a b x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    AlternatingNS.Profiles.periodizer a b x = x - Real.smoothTransition ((x - a) / (b - a)) := by
  simp only [AlternatingNS.Profiles.periodizer, Int.fract_eq_self.2 hx]

theorem periodicDecoder_on_safe {a b m : ℝ} (hab : a < b) (hbm : b < 1) (hma : m < a)
    {x : ℝ} (hx : x ∈ Set.Icc 0 m) : AlternatingNS.Profiles.periodizer a b x = x := by
  rw [periodicDecoder_on_unit ⟨hx.1, by linarith [hx.2]⟩,
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by linarith [hx.2]) (by linarith)), sub_zero]

theorem periodicDecoder_derivatives_bounded {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < 1) (n : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, |iteratedDeriv n (AlternatingNS.Profiles.periodizer a b) x| ≤ M := by
  obtain ⟨C, _, hC⟩ := AlternatingNS.Profiles.periodic_derivatives_bounded (AlternatingNS.Profiles.periodizer a b)
    (AlternatingNS.Profiles.periodizer_periodic a b) (AlternatingNS.Profiles.periodizer_smooth a b ha hab hb) n
  exact ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun x => (hC x).trans (le_max_right _ _)⟩

end Alternating.Memory

namespace Alternating.Memory
open scoped BigOperators
open Finset

noncomputable def safeDecoder (b : ℕ) : ℝ → ℝ :=
  AlternatingNS.Profiles.periodizer ((2 * tailBound b + 1) / 3) ((tailBound b + 2) / 3)

theorem safeDecoder_smooth {b : ℕ} (hb : 2 ≤ b) :
    ContDiff ℝ (⊤ : ℕ∞) (safeDecoder b) := by
  have hm0 := tailBound_nonneg hb
  have hm1 := tailBound_lt_one hb
  exact AlternatingNS.Profiles.periodizer_smooth _ _ (by linarith) (by linarith) (by linarith)

theorem safeDecoder_periodic (b : ℕ) : Function.Periodic (safeDecoder b) 1 :=
  AlternatingNS.Profiles.periodizer_periodic _ _

theorem safeDecoder_on_safe {b : ℕ} (hb : 2 ≤ b) {x : ℝ}
    (hx : x ∈ Set.Icc 0 (tailBound b)) : safeDecoder b x = x := by
  have hm1 := tailBound_lt_one hb
  exact periodicDecoder_on_safe (by linarith) (by linarith) (by linarith) hx

theorem safeDecoder_derivatives_bounded {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, |iteratedDeriv n (safeDecoder b) x| ≤ M := by
  have hm0 := tailBound_nonneg hb
  have hm1 := tailBound_lt_one hb
  exact periodicDecoder_derivatives_bounded (by linarith) (by linarith) (by linarith) n

theorem safe_read_exact {b N : ℕ} (hb : 2 ≤ b) (C : ∀ n, Block b (width N n)) (n : ℕ) :
    safeDecoder b ((b : ℝ) ^ scale N n * donor b N C n) = (C n).code ∧
    safeDecoder b ((b : ℝ) ^ (scale N n + 1 + width N n) * donor b N C n) = (C n).rightCode ∧
    safeDecoder b ((b : ℝ) ^ (scale N n + 1) * donor b N C n) -
      (b : ℝ)⁻¹ ^ width N n *
        safeDecoder b ((b : ℝ) ^ (scale N n + 1 + width N n) * donor b N C n) = (C n).leftCode :=
  read_exact hb C (safeDecoder_periodic b) (fun _ hx => safeDecoder_on_safe hb hx) n

theorem history_nonneg {b N : ℕ} (hb : 0 < b)
    (C : ∀ n, Block b (width N n)) (parity n : ℕ) :
    0 ≤ history b N C parity n := by
  apply sum_nonneg
  intro j _hj
  exact mul_nonneg (AlternatingNS.Scales.ε_nonneg b N j hb) (C j).code_nonneg

theorem history_le {b N : ℕ} (hb : 2 ≤ b)
    (C : ∀ n, Block b (width N n)) (parity n : ℕ) :
    history b N C parity n ≤ ∑ j ∈ range (n + 1), epsilon b N j := by
  calc
    history b N C parity n ≤
        ∑ j ∈ (range (n + 1)).filter (fun j => j % 2 = parity), epsilon b N j := by
      apply sum_le_sum
      intro j _hj
      apply mul_le_of_le_one_right (AlternatingNS.Scales.ε_nonneg b N j (by omega))
      exact ((C j).code_le hb).trans (tailBound_lt_one hb).le
    _ ≤ ∑ j ∈ range (n + 1), epsilon b N j := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro j _hj _
      exact AlternatingNS.Scales.ε_nonneg b N j (by omega)

theorem history_small {b N : ℕ} (hb : 4 ≤ b)
    (C : ∀ n, Block b (width N n)) (parity n : ℕ) :
    history b N C parity n < 1 / 4 :=
  ((history_le (by omega) C parity n).trans (epsilon_sum_range_le (by omega) N (n + 1))).trans_lt
    (AlternatingNS.Scales.initial_memory_small b N hb)

theorem history_succ {b N : ℕ} (C : ∀ n, Block b (width N n)) (parity n : ℕ) :
    history b N C parity (n + 1) = history b N C parity n +
      if (n + 1) % 2 = parity then epsilon b N (n + 1) * (C (n + 1)).code else 0 := by
  simp only [history]
  rw [range_add_one, filter_insert]
  by_cases h : (n + 1) % 2 = parity
  · simp [h, add_comm]
  · simp [h]

theorem alternating_histories_step {b N : ℕ} (C : ∀ n, Block b (width N n)) (n : ℕ) :
    history b N C (n % 2) (n + 1) = donor b N C n ∧
    history b N C ((n + 1) % 2) (n + 1) = history b N C ((n + 1) % 2) n +
      epsilon b N (n + 1) * (C (n + 1)).code := by
  have hparity : (n + 1) % 2 ≠ n % 2 := by omega
  simp [history_succ, hparity, donor]

theorem history_interpolation_mem {b N : ℕ} (hb : 4 ≤ b)
    (C : ∀ n, Block b (width N n)) (parity n : ℕ) {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    (1 - u) * history b N C parity n + u * history b N C parity (n + 1) ∈
      Set.Ico 0 (1 / 4 : ℝ) := by
  have ha0 := history_nonneg (by omega : 0 < b) C parity n
  have hb0 := history_nonneg (by omega : 0 < b) C parity (n + 1)
  have ha1 := history_small hb C parity n
  have hb1 := history_small hb C parity (n + 1)
  refine ⟨add_nonneg (mul_nonneg (by linarith [hu.2]) ha0) (mul_nonneg hu.1 hb0), ?_⟩
  have h : (1 - u) * ((1 / 4 : ℝ) - history b N C parity n) +
      u * ((1 / 4 : ℝ) - history b N C parity (n + 1)) > 0 := by
    rcases hu.1.eq_or_lt with h | h
    · rw [← h]
      simp
      linarith
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (by linarith [hu.2]) (by linarith)) (mul_pos h (by linarith))
  linarith

end Alternating.Memory

end OAI
