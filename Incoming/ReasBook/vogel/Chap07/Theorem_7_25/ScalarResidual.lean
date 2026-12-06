/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.TSVD.ScalarResidual

/-!
# Scalar TSVD discrepancy model

The infinite p-series tail describes the signal past the retained TSVD index.
The residual also includes the variance of the unretained noise modes among
the first `n` modes. The exact model can describe an expected squared residual.
The discrepancy rule compares adjacent indices with the total noise threshold,
and the resulting index family follows the real discrepancy benchmark.
-/

open Filter Asymptotics
open scoped Topology

#check (_root_.Real.rpowTail : ℝ → ℕ → ℝ)

#check (_root_.Real.rpowTail_summable :
  ∀ {r : ℝ}, 1 < r → ∀ m : ℕ, Summable (fun k : ℕ ↦ ((k + m + 1 : ℕ) : ℝ) ^ (-r)))

#check (_root_.Real.rpowTail_succ :
  ∀ (r : ℝ), 1 < r → ∀ m : ℕ,
    _root_.Real.rpowTail r m = ((m : ℝ) + 1) ^ (-r) + _root_.Real.rpowTail r (m + 1))

#check (_root_.Real.rpowTail_lower :
  ∀ {r : ℝ}, 1 < r → ∀ m : ℕ,
    ((m : ℝ) + 1) ^ (1 - r) / (r - 1) ≤ _root_.Real.rpowTail r m)

#check (_root_.Real.rpowTail_pos :
  ∀ {r : ℝ}, 1 < r → ∀ m : ℕ, 0 < _root_.Real.rpowTail r m)

#check (_root_.Real.rpowTail_tendsto_zero :
  ∀ {r : ℝ}, 1 < r → Tendsto (_root_.Real.rpowTail r) atTop (𝓝 0))

#check (_root_.TsvdDiscrepancy.crossing_bounds :
  ∀ {A δ r : ℝ} {m : ℕ}, 0 < A → 0 < δ → 1 < r →
    A * _root_.Real.rpowTail r m ≤ δ * (m : ℝ) →
    (0 < m → δ * ((m - 1 : ℕ) : ℝ) ≤ A * _root_.Real.rpowTail r (m - 1)) →
    let β : ℝ := (A / ((r - 1) * δ)) ^ (1 / r)
    β ≤ (m : ℝ) + 1 ∧ (m : ℝ) ≤ β + 1)

#check (_root_.TsvdDiscrepancy.indexBenchmark_eq_root :
  ∀ {b c p q σ : ℝ}, 0 < b → 0 < c → 1 < p + q → 0 < σ → ∀ {n : ℕ}, 0 < n →
    _root_.TsvdDiscrepancy.indexBenchmark b c p q σ n =
      (b * c / ((p + q - 1) * (σ ^ 2 / (n : ℝ)))) ^ (1 / (p + q)))

#check (_root_.TsvdDiscrepancy.indexBenchmark_tendstoAtTop :
  ∀ {b c p q σ : ℝ}, 0 < b → 0 < c → 1 < p + q → 0 < σ →
    Tendsto (_root_.TsvdDiscrepancy.indexBenchmark b c p q σ) atTop atTop)

#check (_root_.TsvdDiscrepancy.crossing_isEquivalent :
  ∀ {b c p q σ : ℝ} {m : ℕ → ℕ}, 0 < b → 0 < c → 1 < p + q → 0 < σ →
    (∀ᶠ n in atTop,
      b * c * _root_.Real.rpowTail (p + q) (m n) ≤ (σ ^ 2 / (n : ℝ)) * (m n : ℝ) ∧
      (0 < m n → (σ ^ 2 / (n : ℝ)) * ((m n - 1 : ℕ) : ℝ) ≤
        b * c * _root_.Real.rpowTail (p + q) (m n - 1))) →
    IsEquivalent atTop (fun n ↦ (m n : ℝ)) (_root_.TsvdDiscrepancy.indexBenchmark b c p q σ))

#check (_root_.TsvdDiscrepancy.powerResidual : ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℕ → ℝ)

#check (_root_.TsvdDiscrepancy.HasPowerResidualModel : (ℕ → ℕ → ℝ) → ℝ → ℝ → ℝ → ℝ → ℝ → Prop)

#check (_root_.TsvdDiscrepancy.IsResidualDiscrepancyChoiceAt : (ℕ → ℕ → ℝ) → ℝ → ℕ → ℕ → Prop)

#check (_root_.TsvdDiscrepancy.powerResidual_def :
  ∀ (b c p q σ : ℝ) (n m : ℕ), _root_.TsvdDiscrepancy.powerResidual b c p q σ n m =
    b * c * _root_.Real.rpowTail (p + q) m + (σ ^ 2 / (n : ℝ)) * ((n : ℝ) - (m : ℝ)))

#check (_root_.TsvdDiscrepancy.hasPowerResidualModel_iff :
  ∀ (residual : ℕ → ℕ → ℝ) (b c p q σ : ℝ),
    _root_.TsvdDiscrepancy.HasPowerResidualModel residual b c p q σ ↔
      ∀ᶠ n in atTop, ∀ m ≤ n, residual n m = _root_.TsvdDiscrepancy.powerResidual b c p q σ n m)

#check (_root_.TsvdDiscrepancy.isResidualDiscrepancyChoiceAt_iff :
  ∀ (residual : ℕ → ℕ → ℝ) (σ : ℝ) (n m : ℕ),
    _root_.TsvdDiscrepancy.IsResidualDiscrepancyChoiceAt residual σ n m ↔
      m ≤ n ∧ residual n m ≤ σ ^ 2 ∧ (0 < m → σ ^ 2 ≤ residual n (m - 1)))

#check (_root_.TsvdDiscrepancy.exists_discrepancyChoice_eventually :
  ∀ {b c p q σ : ℝ}, 1 < p + q → 0 < σ →
    ∀ᶠ n in atTop, ∃ m, _root_.TsvdDiscrepancy.IsResidualDiscrepancyChoiceAt
      (_root_.TsvdDiscrepancy.powerResidual b c p q σ) σ n m)

/- vogel | Chap07.Theorem_7_25 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Theorem_7_25.ScalarResidual
The eventual exact residual model and adjacent discrepancy rule imply
asymptotic equivalence of the truncation index to the real benchmark.
-/
#check (_root_.TsvdDiscrepancy.isEquivalent_of_powerResidualModel :
  ∀ {residual : ℕ → ℕ → ℝ} {b c p q σ : ℝ} {m : ℕ → ℕ},
    0 < b → 0 < c → 1 < p + q → 0 < σ →
    _root_.TsvdDiscrepancy.HasPowerResidualModel residual b c p q σ →
    (∀ᶠ n in atTop, _root_.TsvdDiscrepancy.IsResidualDiscrepancyChoiceAt residual σ n (m n)) →
    IsEquivalent atTop (fun n ↦ (m n : ℝ)) (_root_.TsvdDiscrepancy.indexBenchmark b c p q σ))
