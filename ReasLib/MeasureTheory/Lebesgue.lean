module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Lebesgue measure on Euclidean space

The Lebesgue measure on finite-dimensional Euclidean space, its defining axioms, and the
existence theorem constructing the canonical measure together with its measurable sets.
-/

namespace MeasureTheory.Lebesgue

/-- The Lebesgue measure axioms for a family `M` of subsets of `Fin n → ℝ` and a function
`m : Set (Fin n → ℝ) → ENNReal`. The family `M` contains every open set and is closed under
complements, countable unions, and countable intersections; `m ∅` is `0` and every value lies
between `0` and `⊤`; `m` is countably additive on pairwise disjoint measurable families;
the unit cube `Set.Icc 0 1` has measure `1`; and translations preserve measurability and
measure. -/
public def IsLebesgueMeasureAxioms (n : ℕ)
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

/-- For every finite dimension `n`, there exist a family of measurable subsets of
`Fin n → ℝ` and an `ENNReal`-valued set function satisfying the Lebesgue measure axioms. -/
public theorem exists_lebesgue_measure_axioms (n : ℕ) :
    ∃ (M : Set (Set (Fin n → ℝ))) (m : Set (Fin n → ℝ) → ENNReal),
      IsLebesgueMeasureAxioms n M m := by
  refine ⟨{ Ω : Set (Fin n → ℝ) | MeasurableSet Ω }, MeasureTheory.volume, ?_⟩
  constructor
  · intro Ω hΩ
    exact hΩ.measurableSet
  constructor
  · intro Ω hΩ
    simpa using (show MeasurableSet Ω from hΩ).compl
  constructor
  · intro Ω hΩ
    have hΩ' : ∀ j : ℕ, MeasurableSet (Ω j) := by
      intro j
      simpa using (hΩ j)
    exact MeasurableSet.iUnion hΩ'
  constructor
  · intro Ω hΩ
    have hΩ' : ∀ j : ℕ, MeasurableSet (Ω j) := by
      intro j
      simpa using (hΩ j)
    exact MeasurableSet.iInter hΩ'
  constructor
  · simp
  constructor
  · intro Ω hΩ
    exact ⟨bot_le, le_top⟩
  constructor
  · intro A hA hpair
    simpa [Function.onFun] using
      (MeasureTheory.measure_iUnion (μ := MeasureTheory.volume) (f := A) hpair hA)
  constructor
  · simpa using
      (Real.volume_Icc_pi (a := (0 : Fin n → ℝ)) (b := (1 : Fin n → ℝ)))
  · intro Ω x hΩ
    refine ⟨?_, ?_⟩
    · simpa [Set.image_add_left] using
        (show MeasurableSet Ω from hΩ).preimage (measurable_const_add (-x))
    · simp [Set.image_add_left]

end MeasureTheory.Lebesgue
