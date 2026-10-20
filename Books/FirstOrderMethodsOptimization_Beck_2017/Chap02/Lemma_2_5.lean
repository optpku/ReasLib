module

public import ReasLib.Analysis.Convex.Farkas
public import ReasLib.LinearAlgebra.LinearIndependent

open Matrix

section

variable {m n : ℕ}

/- Lemma 2.5: Farkas's lemma in implication form, with a nonnegative transpose certificate. -/
#check (farkas_lemma_second_formulation :
  ∀ (c : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ),
    (∀ x : Fin n → ℝ, A *ᵥ x ≤ (0 : Fin m → ℝ) → dotProduct c x ≤ 0) ↔
      ∃ y ∈ Set.Ici (0 : Fin m → ℝ), Aᵀ *ᵥ y = c)

#check (transpose_nonnegative_cone :
  Matrix (Fin m) (Fin n) ℝ → PointedCone ℝ (Fin n → ℝ))

#check (mem_transpose_nonnegative_cone :
  ∀ (A : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → ℝ),
    c ∈ transpose_nonnegative_cone A ↔
      ∃ y ∈ Set.Ici (0 : Fin m → ℝ), Aᵀ *ᵥ y = c)

#check (farkas_lemma_second_formulation_iff_mem_transpose_nonnegative_cone :
  ∀ (c : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ),
    (∀ x : Fin n → ℝ, A *ᵥ x ≤ (0 : Fin m → ℝ) → dotProduct c x ≤ 0) ↔
      c ∈ transpose_nonnegative_cone A)

#check (exists_strictMono_norm_ge_of_unbounded :
  ∀ {ySeq : ℕ → Fin m → ℝ}, ¬ Bornology.IsBounded (Set.range ySeq) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, (k : ℝ) + 1 ≤ ‖ySeq (φ k)‖)

#check (exists_sum_smul_eq_zero_pos_of_not_linearIndepOn :
  ∀ (v : Fin m → Fin n → ℝ) (s : Finset (Fin m)),
    ¬ LinearIndepOn ℝ v (s : Set (Fin m)) →
      ∃ d : Fin m → ℝ, s.sum (fun i ↦ d i • v i) = 0 ∧ ∃ i ∈ s, 0 < d i)

variable (v : Fin m → Fin n → ℝ) (s : Finset (Fin m))

#check (Fintype.linearCombination ℝ (fun i : s ↦ v i) :
  (s → ℝ) →ₗ[ℝ] (Fin n → ℝ))

#check (Fintype.linearCombination_apply ℝ (fun i : s ↦ v i) :
  ∀ a : s → ℝ,
    Fintype.linearCombination ℝ (fun i : s ↦ v i) a = ∑ i : s, a i • v i)

end
