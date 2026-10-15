import Lean
import Mathlib
import Analysis2_Tao_2022.Chap07.section01
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_f275d0576e447792de8f3cc2



section Chap07
section Section01

/-  Definition 7.1 (Measurable sets and Lebesgue measure axioms): for `n ∈ ℕ`, a collection
`M ⊆ 𝒫(ℝ^n)` and a function `m : M → [0, +∞]` (modeled here as
`m : Set (Fin n → ℝ) → ENNReal`) satisfy:
(i) every open set belongs to `M`;
(ii) `M` is closed under complements;
(iv) `M` is closed under countable unions and countable intersections;
(v) `m(∅) = 0`;
(vi) `0 ≤ m(Ω) ≤ +∞` for all `Ω ∈ M`;
(xi) countable additivity on pairwise disjoint measurable families;
(xii) `m([0,1]^n) = 1`;
(xiii) translation invariance: `x + Ω` is measurable and has the same measure. -/

def recovered_0 (n : ℕ)
    (M : Set (Set (Fin n → ℝ))) (m : Set (Fin n → ℝ) → ENNReal) : Prop :=
  (∀ Ω : Set (Fin n → ℝ), IsOpen Ω → Ω ∈ M) ∧
    (∀ Ω : Set (Fin n → ℝ), Ω ∈ M → Ωᶜ ∈ M) ∧
      (∀ Ω : ℕ → Set (Fin n → ℝ), (∀ j : ℕ, Ω j ∈ M) → (⋃ j : ℕ, Ω j) ∈ M) ∧
        (∀ Ω : ℕ → Set (Fin n → ℝ), (∀ j : ℕ, Ω j ∈ M) → (⋂ j : ℕ, Ω j) ∈ M) ∧
          (m ∅ = 0) ∧
            (∀ Ω : Set (Fin n → ℝ), Ω ∈ M → 0 ≤ m Ω ∧ m Ω ≤ ⊤) ∧
              (∀ A : ℕ → Set (Fin n → ℝ),
                (∀ j : ℕ, A j ∈ M) →
                  Pairwise (fun i j : ℕ => Disjoint (A i) (A j)) →
                    m (⋃ j : ℕ, A j) = ∑' j : ℕ, m (A j)) ∧
                (m (Set.Icc (0 : Fin n → ℝ) 1) = 1) ∧
                  (∀ (Ω : Set (Fin n → ℝ)) (x : Fin n → ℝ),
                    Ω ∈ M →
                      (fun y : Fin n → ℝ => x + y) '' Ω ∈ M ∧
                        m ((fun y : Fin n → ℝ => x + y) '' Ω) = m Ω)

/-  Theorem 7.1 (Existence of Lebesgue measure): for each dimension `n`, there exist a
`σ`-algebra `M ⊆ 𝒫(ℝ^n)` and a function `m : M → [0,+∞]` (modeled as
`m : Set (Fin n → ℝ) → ENNReal`) satisfying the Borel property, complementarity,
closure under countable unions and intersections, `m(∅) = 0`, positivity,
countable additivity on pairwise disjoint families, normalization `m([0,1]^n) = 1`,
and translation invariance. -/

example : @recovered_0 = @_root_.MeasureTheory.Lebesgue.IsLebesgueMeasureAxioms := rfl
#print axioms recovered_0
abbrev IsLebesgueMeasureAxioms := @recovered_0

theorem recovered_1 (n : ℕ) :
    ∃ (M : Set (Set (Fin n → ℝ))) (m : Set (Fin n → ℝ) → ENNReal),
      IsLebesgueMeasureAxioms n M m := by
  first
  | exact _root_.MeasureTheory.Lebesgue.exists_lebesgue_measure_axioms
  | solve | apply _root_.MeasureTheory.Lebesgue.exists_lebesgue_measure_axioms <;> assumption

#print axioms recovered_1
end Section01
end Chap07



end Recovery_F_f275d0576e447792de8f3cc2
