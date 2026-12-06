/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.TSVD.Discrepancy

/-!
# TSVD discrepancy choices

The adjacent cutoff rule uses the raw squared data residual and applies
eventually along a discrepancy family.
-/

universe u v

#check (_root_.TsvdDiscrepancy.IsDiscrepancyChoiceAt :
  ∀ {H : Type u} {F : Type v} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F],
    (ℕ → H →L[ℝ] F) → (ℕ → F) → (ℕ → ℕ → F →L[ℝ] H) → ℝ → ℕ → ℕ → Prop)

#check (_root_.TsvdDiscrepancy.isDiscrepancyChoiceAt_iff :
  ∀ {H : Type u} {F : Type v} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : ℕ → H →L[ℝ] F) (d : ℕ → F) (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (σ : ℝ) (n m : ℕ),
    TsvdDiscrepancy.IsDiscrepancyChoiceAt K d Rtsvd σ n m ↔
      m ≤ n ∧ ‖K n (Rtsvd n m (d n)) - d n‖ ^ 2 ≤ σ ^ 2 ∧
        (0 < m → σ ^ 2 ≤ ‖K n (Rtsvd n (m - 1) (d n)) - d n‖ ^ 2))

#check (_root_.TsvdDiscrepancy.IsDiscrepancyChoiceFamily :
  ∀ {H : Type u} {F : Type v} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F],
    (ℕ → H →L[ℝ] F) → (ℕ → F) → (ℕ → ℕ → F →L[ℝ] H) → ℝ → (ℕ → ℕ) → Prop)

/- vogel | Chap07.Theorem_7_25 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Theorem_7_25.DiscrepancyChoice
At positive sample size `n`, mode variance `σ²/n` gives total noise threshold
`σ²` for the raw squared residual. A further division by `n` changes that scale.
An asymptotic discrepancy family satisfies the crossing rule beyond a finite
prefix. Separately, `TsvdDiscrepancy.exists_discrepancyChoice_eventually` gives
eventual admissible choices for the scalar power-law residual under `1 < p + q`
and `0 < σ`.
-/
#check (_root_.TsvdDiscrepancy.isDiscrepancyChoiceFamily_iff :
  ∀ {H : Type u} {F : Type v} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : ℕ → H →L[ℝ] F) (d : ℕ → F) (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (σ : ℝ) (m : ℕ → ℕ),
    TsvdDiscrepancy.IsDiscrepancyChoiceFamily K d Rtsvd σ m ↔
      ∀ᶠ n in Filter.atTop, TsvdDiscrepancy.IsDiscrepancyChoiceAt K d Rtsvd σ n (m n))
