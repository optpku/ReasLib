/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.InfiniteRelaxation
import Mathlib.Tactic.Linarith

/-! Tight feasible assignments, equality systems, and facets of the pure integer infinite relaxation. -/

public section

namespace ReasLib.Optimization.IntegerProgramming.GomoryGroup

variable {q : ℕ}

/-- The value of the group-relaxation validity inequality associated to `π` at the finitely
supported integer assignment `x`. -/
@[expose] def validityValue
    (π : (Fin q → ℝ) → ℝ)
    (x : (Fin q → ℝ) →₀ ℤ) : ℝ :=
  x.sum (fun r n ↦ (n : ℝ) * π r)

/-- Expanding `validityValue π x` gives the sum `∑_r π(r) x(r)` over the finite
support of `x`. -/
@[simp] theorem validityValue_eq_sum
    (π : (Fin q → ℝ) → ℝ)
    (x : (Fin q → ℝ) →₀ ℤ) :
    validityValue π x =
      x.sum (fun r n ↦ (n : ℝ) * π r) :=
  rfl

/-- On every finitely supported integer assignment, the cut value of the midpoint of
two coefficient functions is the average of their cut values. -/
theorem validityValue_eq_midpoint
    {π π₁ π₂ : (Fin q → ℝ) → ℝ}
    {x : (Fin q → ℝ) →₀ ℤ}
    (hmid : π = (1 / 2 : ℝ) • π₁ + (1 / 2 : ℝ) • π₂) :
    validityValue π x =
      (1 / 2 : ℝ) * validityValue π₁ x + (1 / 2 : ℝ) * validityValue π₂ x := by
  subst π
  simpa only [validityValue_eq_sum] using
    (pure_integer_sum_combo (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      (π₁ := π₁) (π₂ := π₂) (x := x))

/-- The equality set `E(π)` consists of the points of `G_f` that are tight for the valid
inequality defined by `π`. -/
@[expose] def equalitySet
    (f : Fin q → ℝ)
    (π : (Fin q → ℝ) → ℝ) : Set ((Fin q → ℝ) →₀ ℤ) :=
  {x |
    x ∈ pure_integer_feasible_set f ∧
      validityValue π x = 1}

/-- Membership in `equalitySet f π` means belonging to `G_f` and satisfying the
tightness equation `∑_r π(r) x(r) = 1`. -/
theorem mem_equalitySet_iff
    {f : Fin q → ℝ} {π : (Fin q → ℝ) → ℝ} {x : (Fin q → ℝ) →₀ ℤ} :
    x ∈ equalitySet f π ↔
      x ∈ pure_integer_feasible_set f ∧
        validityValue π x = 1 :=
  Iff.rfl

/-- Every tight feasible assignment for the midpoint of two functions valid at the same
shift is tight for both components. -/
theorem equalitySet_subset_inter_of_eq_midpoint
    {f : Fin q → ℝ}
    {π π₁ π₂ : (Fin q → ℝ) → ℝ}
    (hπ₁ : pure_integer_valid_function f π₁)
    (hπ₂ : pure_integer_valid_function f π₂)
    (hmid : π = (1 / 2 : ℝ) • π₁ + (1 / 2 : ℝ) • π₂) :
    equalitySet f π ⊆ equalitySet f π₁ ∩ equalitySet f π₂ := by
  intro x hx
  rcases mem_equalitySet_iff.mp hx with ⟨hx_rel, hx_eq⟩
  have hπ₁_ge : 1 ≤ validityValue π₁ x := hπ₁.one_le_sum hx_rel
  have hπ₂_ge : 1 ≤ validityValue π₂ x := hπ₂.one_le_sum hx_rel
  -- The two component cut values are at least one and have average one.
  have havg :
      (1 / 2 : ℝ) * validityValue π₁ x + (1 / 2 : ℝ) * validityValue π₂ x = 1 :=
    (validityValue_eq_midpoint hmid).symm.trans hx_eq
  have hπ₁_eq : validityValue π₁ x = 1 := by
    linarith only [hπ₁_ge, hπ₂_ge, havg]
  have hπ₂_eq : validityValue π₂ x = 1 := by
    linarith only [hπ₁_ge, hπ₂_ge, havg]
  exact ⟨mem_equalitySet_iff.mpr ⟨hx_rel, hπ₁_eq⟩,
    mem_equalitySet_iff.mpr ⟨hx_rel, hπ₂_eq⟩⟩

/-- A coefficient function `π'` solves the equalities `E(π)` when its validity value is
`1` on every tight feasible assignment of `π`. -/
@[expose] def SolvesEqualitySystem
    (f : Fin q → ℝ)
    (π π' : (Fin q → ℝ) → ℝ) : Prop :=
  ∀ ⦃x : (Fin q → ℝ) →₀ ℤ⦄, x ∈ equalitySet f π →
    validityValue π' x = 1

/-- A solution of the equality system `E(π)` evaluates to `1` on each point of `E(π)`. -/
theorem SolvesEqualitySystem.apply
    {f : Fin q → ℝ} {π π' : (Fin q → ℝ) → ℝ}
    (hπ' : SolvesEqualitySystem f π π')
    {x : (Fin q → ℝ) →₀ ℤ}
    (hx : x ∈ equalitySet f π) :
    validityValue π' x = 1 :=
  hπ' hx

/-- The solution set of `E(π)` consists of the coefficient functions whose validity value
is `1` on every tight feasible assignment of `π`. -/
@[expose] def equalitySolutionSet
    (f : Fin q → ℝ)
    (π : (Fin q → ℝ) → ℝ) : Set ((Fin q → ℝ) → ℝ) :=
  {π' | SolvesEqualitySystem f π π'}

/-- Membership in `equalitySolutionSet f π` is exactly the condition of solving all
equalities from `E(π)`. -/
theorem mem_equalitySolutionSet_iff
    {f : Fin q → ℝ} {π π' : (Fin q → ℝ) → ℝ} :
    π' ∈ equalitySolutionSet f π ↔
      SolvesEqualitySystem f π π' :=
  Iff.rfl

/-- The equality set `E(π)` determines `π` among valid functions when every valid `π'` whose
equality set contains `E(π)` coincides with `π`. -/
@[expose] def EqualitySetDeterminesValidFunction
    (f : Fin q → ℝ)
    (π : (Fin q → ℝ) → ℝ) : Prop :=
  ∀ {π' : (Fin q → ℝ) → ℝ},
    pure_integer_valid_function f π' →
    equalitySet f π ⊆ equalitySet f π' →
    π' = π

/-- A determining equality set identifies every valid function whose equality set contains it. -/
theorem EqualitySetDeterminesValidFunction.eq_of_subset_equality_set
    {f : Fin q → ℝ} {π π' : (Fin q → ℝ) → ℝ}
    (hπ : EqualitySetDeterminesValidFunction f π)
    (hπ' : pure_integer_valid_function f π')
    (hsubset : equalitySet f π ⊆ equalitySet f π') :
    π' = π :=
  hπ hπ' hsubset

/-- The equality system `E(π)` has `π` as its unique solution. -/
@[expose] def HasUniqueEqualitySolution
    (f : Fin q → ℝ)
    (π : (Fin q → ℝ) → ℝ) : Prop :=
  ∀ {π' : (Fin q → ℝ) → ℝ},
    π' ∈ equalitySolutionSet f π →
    π' = π

/-- If `E(π)` has a unique solution, every solution coincides with `π`. -/
theorem HasUniqueEqualitySolution.eq
    {f : Fin q → ℝ} {π π' : (Fin q → ℝ) → ℝ}
    (hπ : HasUniqueEqualitySolution f π)
    (hπ' : π' ∈ equalitySolutionSet f π) :
    π' = π :=
  hπ hπ'

/-- A function `π` defines a facet of `G_f` when it is valid and every valid function whose
equality set contains `E(π)` coincides with `π`. -/
class IsFacet
    (f : Fin q → ℝ)
    (π : (Fin q → ℝ) → ℝ) : Prop extends pure_integer_valid_function f π where
  /-- Every valid function whose equality set contains `E(π)` is equal to `π`. -/
  eq_of_subset_equality_set {π' : (Fin q → ℝ) → ℝ}
      (hπ' : pure_integer_valid_function f π')
      (hsubset : equalitySet f π ⊆ equalitySet f π') :
      π' = π

/-- If a facet-defining function is the midpoint of two functions valid at the same
shift, both components coincide with the facet-defining function. -/
theorem IsFacet.eq_of_eq_midpoint
    {f : Fin q → ℝ}
    {π π₁ π₂ : (Fin q → ℝ) → ℝ}
    (hπ : IsFacet f π)
    (hπ₁ : pure_integer_valid_function f π₁)
    (hπ₂ : pure_integer_valid_function f π₂)
    (hmid : π = (1 / 2 : ℝ) • π₁ + (1 / 2 : ℝ) • π₂) :
    π = π₁ ∧ π = π₂ := by
  have hsubset := equalitySet_subset_inter_of_eq_midpoint hπ₁ hπ₂ hmid
  have hsubset₁ : equalitySet f π ⊆ equalitySet f π₁ := by
    intro x hx
    exact (hsubset hx).1
  have hsubset₂ : equalitySet f π ⊆ equalitySet f π₂ := by
    intro x hx
    exact (hsubset hx).2
  -- Each valid component retains the facet's equality set, so facet uniqueness applies.
  exact ⟨(hπ.eq_of_subset_equality_set hπ₁ hsubset₁).symm,
    (hπ.eq_of_subset_equality_set hπ₂ hsubset₂).symm⟩

/-- A coefficient function defining a facet of the pure integer Gomory group relaxation
is an extreme valid function at the same shift. -/
theorem IsFacet.isExtreme
    {f : Fin q → ℝ}
    {π : (Fin q → ℝ) → ℝ}
    (hπ : IsFacet f π) :
    pure_integer_extreme_valid_function f π := by
  refine
    { nonneg := hπ.nonneg
      one_le_sum := hπ.one_le_sum
      eq_of_eq_midpoint := ?_ }
  intro π₁ π₂ hπ₁ hπ₂ hmid
  exact hπ.eq_of_eq_midpoint hπ₁ hπ₂ hmid

/-- `IsFacet f π` unfolds to validity of `π` together with
uniqueness among valid functions having all equalities of `π`. -/
theorem isFacet_iff
    {f : Fin q → ℝ} {π : (Fin q → ℝ) → ℝ} :
    IsFacet f π ↔
      pure_integer_valid_function f π ∧
        EqualitySetDeterminesValidFunction f π := by
  constructor
  · intro hπ
    refine ⟨{ nonneg := hπ.nonneg, one_le_sum := hπ.one_le_sum }, ?_⟩
    intro π' hπ' hsubset
    exact hπ.eq_of_subset_equality_set hπ' hsubset
  · rintro ⟨hπ, hfacet⟩
    refine
      { nonneg := hπ.nonneg
        one_le_sum := hπ.one_le_sum
        eq_of_subset_equality_set := ?_ }
    intro π' hπ' hsubset
    exact hfacet hπ' hsubset

/-- Every function is a solution of its own equality set. -/
theorem self_mem_equalitySolutionSet
    {f : Fin q → ℝ} {π : (Fin q → ℝ) → ℝ} :
    π ∈ equalitySolutionSet f π := by
  intro x hx
  exact hx.2

/-- If a valid function is the unique solution of its equality set, then it defines a facet
of `G_f`. -/
theorem isFacet_of_valid_of_uniqueEqualitySolution
    {f : Fin q → ℝ}
    {π : (Fin q → ℝ) → ℝ}
    (hπ : pure_integer_valid_function f π)
    (hE : HasUniqueEqualitySolution f π) :
    IsFacet f π := by
  rw [isFacet_iff]
  refine ⟨hπ, ?_⟩
  intro π' hπ' hsubset
  apply hE.eq
  rw [mem_equalitySolutionSet_iff]
  intro x hx
  exact (hsubset hx).2

/-- A minimal valid function `π` defines a facet of `G_f` if its equality system `E(π)`
has no other solution than `π` itself. -/
theorem isFacet_of_minimalValid_of_uniqueEqualitySolution
    {f : Fin q → ℝ}
    {π : (Fin q → ℝ) → ℝ}
    (hπ : pure_integer_minimal_valid_function f π)
    (hE : HasUniqueEqualitySolution f π) :
    IsFacet f π :=
  isFacet_of_valid_of_uniqueEqualitySolution
    { nonneg := hπ.nonneg, one_le_sum := hπ.one_le_sum } hE

end ReasLib.Optimization.IntegerProgramming.GomoryGroup
