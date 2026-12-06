/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.PSeries
public import ReasLib.Analysis.SumIntegralComparisons
public import ReasLib.Analysis.PSeries

/-!
# Power-sum estimates for Theorem 7.16

Integral comparison gives the leading constants in the TSVD error:
`∑_{i ≤ m} i^p ~ m^(p+1)/(p+1)` and
`∑_{i > m} i^(-q) ~ m^(1-q)/(q-1)`. After normalization, both errors
are bounded by `1/m`, which gives the required limits directly.
-/

public section

open Filter
open scoped Topology BigOperators

/- vogel | Chap07.Theorem_7_16 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Theorem_7_16.PowerSums: ReasBook revision af770e90ea20dc31b794cb6da9b2ccec9c34d929. -/
#check (_root_.Real.sum_range_succ_rpow_bounds :
  ∀ {p : ℝ}, 0 < p → ∀ m : ℕ,
    (m : ℝ) ^ (p + 1) / (p + 1) ≤ ∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ p ∧
    (∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ p) ≤
      (m : ℝ) ^ (p + 1) / (p + 1) + (m : ℝ) ^ p)

#check (_root_.Real.tendsto_sum_range_succ_rpow_div :
  ∀ {p : ℝ}, 0 < p →
    Tendsto (fun m : ℕ ↦ (∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ p) /
      (m : ℝ) ^ (p + 1)) atTop (𝓝 (1 / (p + 1))))

#check (_root_.Real.tsum_nat_add_succ_rpow_bounds :
  ∀ {q : ℝ}, 1 < q → ∀ {m : ℕ}, 0 < m →
    (m : ℝ) ^ (1 - q) / (q - 1) - (m : ℝ) ^ (-q) ≤
      ∑' k : ℕ, ((k + m + 1 : ℕ) : ℝ) ^ (-q) ∧
    (∑' k : ℕ, ((k + m + 1 : ℕ) : ℝ) ^ (-q)) ≤
      (m : ℝ) ^ (1 - q) / (q - 1))

#check (_root_.Real.tendsto_tsum_nat_add_succ_rpow_div :
  ∀ {q : ℝ}, 1 < q →
    Tendsto (fun m : ℕ ↦ (∑' k : ℕ, ((k + m + 1 : ℕ) : ℝ) ^ (-q)) /
      (m : ℝ) ^ (1 - q)) atTop (𝓝 (1 / (q - 1))))

namespace TsvdEstimation

theorem powerSum_normalized_tendsto {p : ℝ} (hp : 0 < p) :
    Tendsto (fun m : ℕ ↦ (∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ p) /
      (m : ℝ) ^ (p + 1)) atTop (𝓝 (1 / (p + 1))) :=
  _root_.Real.tendsto_sum_range_succ_rpow_div hp

theorem powerTail_bounds {q : ℝ} (hq : 1 < q) {m : ℕ} (hm : 0 < m) :
    (m : ℝ) ^ (1 - q) / (q - 1) - (m : ℝ) ^ (-q) ≤
      ∑' k : ℕ, ((k + m + 1 : ℕ) : ℝ) ^ (-q) ∧
    (∑' k : ℕ, ((k + m + 1 : ℕ) : ℝ) ^ (-q)) ≤
      (m : ℝ) ^ (1 - q) / (q - 1) :=
  _root_.Real.tsum_nat_add_succ_rpow_bounds hq hm

theorem powerTail_normalized_tendsto {q : ℝ} (hq : 1 < q) :
    Tendsto (fun m : ℕ ↦ (∑' k : ℕ, ((k + m + 1 : ℕ) : ℝ) ^ (-q)) /
      (m : ℝ) ^ (1 - q)) atTop (𝓝 (1 / (q - 1))) :=
  _root_.Real.tendsto_tsum_nat_add_succ_rpow_div hq

end TsvdEstimation
