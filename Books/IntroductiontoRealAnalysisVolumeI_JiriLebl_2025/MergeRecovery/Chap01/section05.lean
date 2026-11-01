import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap01.section05
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Set.Countable
import Mathlib.NumberTheory.Real.Irrational
import ReasLib.Analysis.Real.Decimal
import ReasLib.Data.Nat.Triangle
import ReasLib.MergeRecovery.PrivateAccess
import ReasLib.NumberTheory.IncreasingZeroBlocks

open Filter
open scoped BigOperators

section Chap01
section Section05

/- The partial sum `D n` of the decimal expansion determined by `digits`. -/
lemma one_div_pow_ten_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 1 / (10 : ℝ) ^ n < ε := by
  have hlimit :
      Tendsto (fun n : ℕ => (1 / (10 : ℝ)) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num : |(1 / (10 : ℝ))| < 1)
  have hsmall := (tendsto_order.1 hlimit).2 ε hε
  rcases (eventually_atTop.1 hsmall) with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  have hN' := hN N le_rfl
  -- `((1/10)^N) = 1 / 10^N`.
  simpa [one_div, inv_pow] using hN'

/- Using the supremum of decimal prefixes gives an `x` satisfying the decimal bounds. -/
theorem cantor_uncountable_Ioc :
    ¬ Set.Countable (Set.Ioc (0 : ℝ) 1) := by
  intro hcount
  classical
  have hnonempty : (Set.Ioc (0 : ℝ) 1).Nonempty := ⟨1, by constructor <;> norm_num⟩
  obtain ⟨f, hf⟩ :=
    (Set.countable_iff_exists_surjective (s := Set.Ioc (0 : ℝ) 1) hnonempty).1 hcount
  rcases diagonal_not_in_enumeration (f := f) with ⟨y, hyIoc, hy_ne⟩
  rcases hf ⟨y, hyIoc⟩ with ⟨n, hfn⟩
  have hy_eq : (f n : ℝ) = y := by
    simpa using congrArg Subtype.val hfn
  exact hy_ne n hy_eq.symm

/- Proposition 1.5.3: If a rational number `x ∈ (0, 1]` has decimal expansion
`0.d₁d₂d₃…`, then its digits eventually repeat, i.e., there exist positive
integers `N` and `P` such that `dₙ = dₙ₊ₚ` for all `n ≥ N`. -/
end Section05
end Chap01
