module

public import ReasLib.Analysis.Convex.StdSimplexRecursion

open scoped BigOperators

/- Helper for Lemma 13.19: the generic barycentric recursion
`v^{k+1} = (1 - λ_k) v^k + λ_k e_{i_k}` on the standard simplex. -/
#check (simplex_vertex_weight_recursion :
  ∀ {l : ℕ}, (ℕ → ℝ) → (ℕ → Fin l) → (Fin l → ℝ) → ℕ → Fin l → ℝ)

/- Helper for Lemma 13.19: the generic simplex-weight recursion preserves membership in the
standard simplex under `0 ≤ λ_k ≤ 1`. -/
#check (simplex_vertex_weight_recursion_mem_stdSimplex :
  ∀ {l : ℕ} {lam : ℕ → ℝ} {i : ℕ → Fin l} {v0 : stdSimplex ℝ (Fin l)},
    (∀ k, 0 ≤ lam k) → (∀ k, lam k ≤ 1) →
    ∀ k, simplex_vertex_weight_recursion lam i (v0 : Fin l → ℝ) k ∈ stdSimplex ℝ (Fin l))

/- Helper for Lemma 13.19: every generic barycentric coordinate stays above the initial
coordinate times the complementary product `∏_{n<k} (1 - λ_n)`. -/
#check (simplex_vertex_weight_recursion_prod_lower_bound :
  ∀ {l : ℕ} {lam : ℕ → ℝ} {i : ℕ → Fin l} {v0 : stdSimplex ℝ (Fin l)},
    (∀ k, 0 ≤ lam k) → (∀ k, lam k ≤ 1) →
    ∀ k j, (∏ n ∈ Finset.range k, (1 - lam n)) * v0 j ≤
      simplex_vertex_weight_recursion lam i (v0 : Fin l → ℝ) k j)

/- Helper for Lemma 13.19: if the generic stepsizes are summable and satisfy `0 ≤ λ_k < 1`,
then every barycentric coordinate stays uniformly above a positive multiple of its initial value. -/
#check (simplex_vertex_weight_recursion_lower_bound_of_summable :
  ∀ {l : ℕ} {lam : ℕ → ℝ} {i : ℕ → Fin l} {v0 : stdSimplex ℝ (Fin l)},
    (∀ k, 0 ≤ lam k) → (∀ k, lam k < 1) → Summable lam →
    ∃ δ > 0, ∀ k j, δ * v0 j ≤
      simplex_vertex_weight_recursion lam i (v0 : Fin l → ℝ) k j)
