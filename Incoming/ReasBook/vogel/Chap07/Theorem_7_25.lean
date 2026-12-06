/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.TSVD.Discrepancy

/-!
# TSVD discrepancy asymptotics

Under the exact power-law residual model, an admissible integer discrepancy
family is asymptotically equivalent to the index benchmark in equation (7.89)
of Curtis R. Vogel's *Computational Methods for Inverse Problems* (2002).
-/

open scoped Asymptotics
universe u v
open TsvdDiscrepancy

/- vogel | Chap07.Theorem_7_25 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Theorem_7_25
The exact power-law model is a substantive hypothesis on the raw squared
residual at all admissible cutoffs for sufficiently large sample sizes. Noise moment conditions
alone do not control one fixed sample. The scalar theorem
`TsvdDiscrepancy.isEquivalent_of_powerResidualModel` also applies directly to expected residuals.
The proof bounds the index within one of the benchmark using integral tail
bounds; it assumes neither the desired asymptotic rate nor an inconsistent
infinite Hilbert-space white-noise vector. -/
#check (_root_.TsvdDiscrepancy.isEquivalent_indexBenchmark :
  ∀ {H : Type u} {F : Type v} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : ℕ → H →L[ℝ] F) (d : ℕ → F)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (b c p q σ : ℝ) (m : ℕ → ℕ)
    (hb : 0 < b) (hc : 0 < c) (hp : 1 < p) (hq : 1 < q) (hσ : 0 < σ)
    (hmodel : HasPowerResidualModel
      (fun n m ↦ ‖K n (Rtsvd n m (d n)) - d n‖ ^ 2) b c p q σ)
    (hchoice : IsDiscrepancyChoiceFamily K d Rtsvd σ m),
    Asymptotics.IsEquivalent Filter.atTop
      (fun n ↦ (m n : ℝ)) (indexBenchmark b c p q σ))

/- The `=Θ` consequence of the TSVD discrepancy asymptotic equivalence. -/
#check (_root_.TsvdDiscrepancy.isTheta_indexBenchmark :
  ∀ {H : Type u} {F : Type v} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : ℕ → H →L[ℝ] F) (d : ℕ → F)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (b c p q σ : ℝ) (m : ℕ → ℕ)
    (hb : 0 < b) (hc : 0 < c) (hp : 1 < p) (hq : 1 < q) (hσ : 0 < σ)
    (hmodel : HasPowerResidualModel
      (fun n m ↦ ‖K n (Rtsvd n m (d n)) - d n‖ ^ 2) b c p q σ)
    (hchoice : IsDiscrepancyChoiceFamily K d Rtsvd σ m),
    (fun n ↦ (m n : ℝ)) =Θ[Filter.atTop] indexBenchmark b c p q σ)
