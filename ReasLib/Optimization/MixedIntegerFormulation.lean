/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import ReasLib.Optimization.FeasibleRegion

/-!
# Mixed-integer linear formulations

An extended formulation replaces a feasible set and its objective by a
linear objective on a system of inequalities with selected integer
coordinates. Feasible points lift to the extended system and project
back with their objective values preserved.

For systems representing the same mixed-integer set, containment and
equality of their LP relaxations describe which formulations are
stronger, equivalent, or incomparable. A perfect formulation has the
prescribed mixed-integer points and agrees with them on the attained
maximum of every linear objective.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014),
  Sections 1.4, 2.2, and 2.14.
-/

open scoped BigOperators

@[expose] public section

/-- A mixed-integer linear extended formulation for maximizing a function over a feasible set.
Each original feasible point lifts to an extended feasible vector, and each extended feasible
vector projects to an original feasible point, with the same objective value in both directions. -/
structure MixedIntegerLinearFormulation (n : ℕ) (P : Set (Fin n → ℝ))
    (objective : (Fin n → ℝ) → ℝ) where
  vars : ℕ
  constraints : ℕ
  xEmbedding : Fin n ↪ Fin vars
  integerVars : Finset (Fin vars)
  A : Matrix (Fin constraints) (Fin vars) ℝ
  b : Fin constraints → ℝ
  c : Fin vars → ℝ
  of_original :
    ∀ ⦃x : Fin n → ℝ⦄, x ∈ P →
      ∃ y : Fin vars → ℝ,
        (∀ j ∈ integerVars, ∃ z : ℤ, y j = (z : ℝ)) ∧
        (∀ i, y (xEmbedding i) = x i) ∧
        (∀ r, (A.mulVec y) r ≤ b r) ∧
        objective x = ∑ j, c j * y j
  to_original :
    ∀ ⦃y : Fin vars → ℝ⦄,
      (∀ j ∈ integerVars, ∃ z : ℤ, y j = (z : ℝ)) →
      (∀ r, (A.mulVec y) r ≤ b r) →
      (fun i ↦ y (xEmbedding i)) ∈ P ∧
        objective (fun i ↦ y (xEmbedding i)) = ∑ j, c j * y j

namespace MixedIntegerLinearFormulation

variable {n : ℕ} {P : Set (Fin n → ℝ)} {objective : (Fin n → ℝ) → ℝ}

/-- The extended vectors with integer values at the declared positions and satisfying every
matrix row inequality. -/
def feasibleSet (F : MixedIntegerLinearFormulation n P objective) : Set (Fin F.vars → ℝ) :=
  {y | (∀ j ∈ F.integerVars, ∃ z : ℤ, y j = (z : ℝ)) ∧
    (∀ r, (F.A.mulVec y) r ≤ F.b r)}

/-- Read the original coordinates of an extended vector along the coordinate embedding. -/
def project (F : MixedIntegerLinearFormulation n P objective) (y : Fin F.vars → ℝ) :
    Fin n → ℝ :=
  fun i ↦ y (F.xEmbedding i)

/-- Evaluate the linear objective of the extended formulation at an extended vector. -/
def objectiveValue (F : MixedIntegerLinearFormulation n P objective) (y : Fin F.vars → ℝ) : ℝ :=
  ∑ j, F.c j * y j

/-- Extended feasibility is equivalent to the declared integrality and row inequality conditions. -/
theorem mem_feasibleSet (F : MixedIntegerLinearFormulation n P objective) {y : Fin F.vars → ℝ} :
    y ∈ F.feasibleSet ↔ (∀ j ∈ F.integerVars, ∃ z : ℤ, y j = (z : ℝ)) ∧
      (∀ r, (F.A.mulVec y) r ≤ F.b r) :=
  Iff.rfl

/-- An original point is feasible exactly when it is the projection of an extended feasible
vector. -/
theorem mem_iff_exists_feasible_project (F : MixedIntegerLinearFormulation n P objective)
    {x : Fin n → ℝ} : x ∈ P ↔ ∃ y ∈ F.feasibleSet, F.project y = x := by
  constructor
  · intro hx
    obtain ⟨y, hyInt, hyCoord, hyRows, _⟩ := F.of_original hx
    exact ⟨y, (F.mem_feasibleSet).2 ⟨hyInt, hyRows⟩, funext hyCoord⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨hyInt, hyRows⟩ := (F.mem_feasibleSet).1 hy
    exact (F.to_original hyInt hyRows).1

end MixedIntegerLinearFormulation

namespace MixedIntegerFormulation

/-- The first mixed-integer representation is better than the second when the
two systems represent the same mixed-integer set and the first LP relaxation is contained in the
second. -/
structure Better
    {m₁ m₂ n p : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (G₁ : Matrix (Fin m₁) (Fin p) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (A₂ : Matrix (Fin m₂) (Fin n) ℝ)
    (G₂ : Matrix (Fin m₂) (Fin p) ℝ)
    (b₂ : Fin m₂ → ℝ) : Prop where
  sameRepresentedSet :
    realMixedIntegerLinearSet A₁ G₁ b₁ = realMixedIntegerLinearSet A₂ G₂ b₂
  relaxationSubset :
    real_mixed_polyhedron A₁ G₁ b₁ ⊆ real_mixed_polyhedron A₂ G₂ b₂

/-- Construct `Better A₁ G₁ b₁ A₂ G₂ b₂` from equality of the represented
mixed-integer sets and inclusion of the first LP relaxation in the second. -/
def Better.ofConditions
    {m₁ m₂ n p : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (G₁ : Matrix (Fin m₁) (Fin p) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (A₂ : Matrix (Fin m₂) (Fin n) ℝ)
    (G₂ : Matrix (Fin m₂) (Fin p) ℝ)
    (b₂ : Fin m₂ → ℝ)
    (hSameRepresentedSet :
      realMixedIntegerLinearSet A₁ G₁ b₁ = realMixedIntegerLinearSet A₂ G₂ b₂)
    (hRelaxationSubset :
      real_mixed_polyhedron A₁ G₁ b₁ ⊆ real_mixed_polyhedron A₂ G₂ b₂) :
    Better A₁ G₁ b₁ A₂ G₂ b₂ :=
  { sameRepresentedSet := hSameRepresentedSet
    relaxationSubset := hRelaxationSubset }

/-- Unfold `Better A₁ G₁ b₁ A₂ G₂ b₂` into common represented-set equality
and inclusion of the first LP relaxation in the second. -/
theorem better_iff
    {m₁ m₂ n p : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (G₁ : Matrix (Fin m₁) (Fin p) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (A₂ : Matrix (Fin m₂) (Fin n) ℝ)
    (G₂ : Matrix (Fin m₂) (Fin p) ℝ)
    (b₂ : Fin m₂ → ℝ) :
    Better A₁ G₁ b₁ A₂ G₂ b₂ ↔
      realMixedIntegerLinearSet A₁ G₁ b₁ = realMixedIntegerLinearSet A₂ G₂ b₂ ∧
        real_mixed_polyhedron A₁ G₁ b₁ ⊆ real_mixed_polyhedron A₂ G₂ b₂ := by
  constructor
  · intro h
    -- Project the two defining fields of the structure into the target conjunction.
    exact ⟨h.sameRepresentedSet, h.relaxationSubset⟩
  · rintro ⟨hSameRepresentedSet, hRelaxationSubset⟩
    -- Repackage the same data through the canonical constructor.
    exact Better.ofConditions
      A₁ G₁ b₁ A₂ G₂ b₂ hSameRepresentedSet hRelaxationSubset

/-- Two mixed-integer representations are equivalent when they represent the
same mixed-integer set and have the same LP relaxation. -/
structure Equivalent
    {m₁ m₂ n p : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (G₁ : Matrix (Fin m₁) (Fin p) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (A₂ : Matrix (Fin m₂) (Fin n) ℝ)
    (G₂ : Matrix (Fin m₂) (Fin p) ℝ)
    (b₂ : Fin m₂ → ℝ) : Prop where
  sameRepresentedSet :
    realMixedIntegerLinearSet A₁ G₁ b₁ = realMixedIntegerLinearSet A₂ G₂ b₂
  sameRelaxation :
    real_mixed_polyhedron A₁ G₁ b₁ = real_mixed_polyhedron A₂ G₂ b₂

/-- Construct `Equivalent A₁ G₁ b₁ A₂ G₂ b₂` from equality of both the
represented mixed-integer sets and the LP relaxations. -/
def Equivalent.ofConditions
    {m₁ m₂ n p : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (G₁ : Matrix (Fin m₁) (Fin p) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (A₂ : Matrix (Fin m₂) (Fin n) ℝ)
    (G₂ : Matrix (Fin m₂) (Fin p) ℝ)
    (b₂ : Fin m₂ → ℝ)
    (hSameRepresentedSet :
      realMixedIntegerLinearSet A₁ G₁ b₁ = realMixedIntegerLinearSet A₂ G₂ b₂)
    (hSameRelaxation :
      real_mixed_polyhedron A₁ G₁ b₁ = real_mixed_polyhedron A₂ G₂ b₂) :
    Equivalent A₁ G₁ b₁ A₂ G₂ b₂ :=
  { sameRepresentedSet := hSameRepresentedSet
    sameRelaxation := hSameRelaxation }

/-- Unfold `Equivalent A₁ G₁ b₁ A₂ G₂ b₂` into common represented-set
equality and equality of the two LP relaxations. -/
theorem equivalent_iff
    {m₁ m₂ n p : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (G₁ : Matrix (Fin m₁) (Fin p) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (A₂ : Matrix (Fin m₂) (Fin n) ℝ)
    (G₂ : Matrix (Fin m₂) (Fin p) ℝ)
    (b₂ : Fin m₂ → ℝ) :
    Equivalent A₁ G₁ b₁ A₂ G₂ b₂ ↔
      realMixedIntegerLinearSet A₁ G₁ b₁ = realMixedIntegerLinearSet A₂ G₂ b₂ ∧
        real_mixed_polyhedron A₁ G₁ b₁ = real_mixed_polyhedron A₂ G₂ b₂ := by
  constructor
  · intro h
    -- Project the represented-set and relaxation equalities from the structure.
    exact ⟨h.sameRepresentedSet, h.sameRelaxation⟩
  · rintro ⟨hSameRepresentedSet, hSameRelaxation⟩
    -- Reassemble the structure from those two equalities.
    exact Equivalent.ofConditions
      A₁ G₁ b₁ A₂ G₂ b₂ hSameRepresentedSet hSameRelaxation

/-- Two mixed-integer representations are incomparable when they represent
the same mixed-integer set, yet each LP relaxation contains a point outside the other. -/
structure Incomparable
    {m₁ m₂ n p : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (G₁ : Matrix (Fin m₁) (Fin p) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (A₂ : Matrix (Fin m₂) (Fin n) ℝ)
    (G₂ : Matrix (Fin m₂) (Fin p) ℝ)
    (b₂ : Fin m₂ → ℝ) : Prop where
  sameRepresentedSet :
    realMixedIntegerLinearSet A₁ G₁ b₁ = realMixedIntegerLinearSet A₂ G₂ b₂
  firstDifferenceNonempty :
    Set.Nonempty (real_mixed_polyhedron A₁ G₁ b₁ \ real_mixed_polyhedron A₂ G₂ b₂)
  secondDifferenceNonempty :
    Set.Nonempty (real_mixed_polyhedron A₂ G₂ b₂ \ real_mixed_polyhedron A₁ G₁ b₁)

/-- Construct `Incomparable A₁ G₁ b₁ A₂ G₂ b₂` from equality of the
represented mixed-integer sets together with nonempty LP-relaxation differences in both
directions. -/
def Incomparable.ofConditions
    {m₁ m₂ n p : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (G₁ : Matrix (Fin m₁) (Fin p) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (A₂ : Matrix (Fin m₂) (Fin n) ℝ)
    (G₂ : Matrix (Fin m₂) (Fin p) ℝ)
    (b₂ : Fin m₂ → ℝ)
    (hSameRepresentedSet :
      realMixedIntegerLinearSet A₁ G₁ b₁ = realMixedIntegerLinearSet A₂ G₂ b₂)
    (hFirstDifferenceNonempty :
      Set.Nonempty (real_mixed_polyhedron A₁ G₁ b₁ \ real_mixed_polyhedron A₂ G₂ b₂))
    (hSecondDifferenceNonempty :
      Set.Nonempty (real_mixed_polyhedron A₂ G₂ b₂ \ real_mixed_polyhedron A₁ G₁ b₁)) :
    Incomparable A₁ G₁ b₁ A₂ G₂ b₂ :=
  { sameRepresentedSet := hSameRepresentedSet
    firstDifferenceNonempty := hFirstDifferenceNonempty
    secondDifferenceNonempty := hSecondDifferenceNonempty }

/-- Unfold `Incomparable A₁ G₁ b₁ A₂ G₂ b₂` into common represented-set
equality together with nonempty differences in both directions between the two LP relaxations. -/
theorem incomparable_iff
    {m₁ m₂ n p : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (G₁ : Matrix (Fin m₁) (Fin p) ℝ)
    (b₁ : Fin m₁ → ℝ)
    (A₂ : Matrix (Fin m₂) (Fin n) ℝ)
    (G₂ : Matrix (Fin m₂) (Fin p) ℝ)
    (b₂ : Fin m₂ → ℝ) :
    Incomparable A₁ G₁ b₁ A₂ G₂ b₂ ↔
      realMixedIntegerLinearSet A₁ G₁ b₁ = realMixedIntegerLinearSet A₂ G₂ b₂ ∧
        Set.Nonempty (real_mixed_polyhedron A₁ G₁ b₁ \ real_mixed_polyhedron A₂ G₂ b₂) ∧
          Set.Nonempty (real_mixed_polyhedron A₂ G₂ b₂ \ real_mixed_polyhedron A₁ G₁ b₁) := by
  constructor
  · intro h
    -- Project the shared represented set and the two strict-difference witnesses.
    exact ⟨h.sameRepresentedSet, h.firstDifferenceNonempty, h.secondDifferenceNonempty⟩
  · rintro ⟨hSameRepresentedSet, hFirstDifferenceNonempty, hSecondDifferenceNonempty⟩
    -- Repackage the same witnesses into the incomparable-formulation structure.
    exact Incomparable.ofConditions
      A₁ G₁ b₁ A₂ G₂ b₂ hSameRepresentedSet hFirstDifferenceNonempty
      hSecondDifferenceNonempty

variable {n p m' : ℕ}

/-- A relaxation set `P'` is a perfect formulation for `S` when its mixed-integer points
are exactly `S` and both sets have the same attained maxima for every mixed linear objective. -/
structure Perfect
    (S P' : Set (MixedRealPoint n p)) : Prop where
  mixedIntegerSet_eq : S = mixed_integer_points P'
  isGreatest_iff :
    ∀ (c : Fin n → ℝ) (h : Fin p → ℝ) (z : ℝ),
      IsGreatest (mixed_linear_objective c h '' S) z ↔
        IsGreatest (mixed_linear_objective c h '' P') z

/-- Construct `Perfect S P'` from equality with the mixed-integer points of `P'`
and equivalence of attained greatest values for every mixed linear objective. -/
def Perfect.ofIff
    (S P' : Set (MixedRealPoint n p))
    (hMixedIntegerSet : S = mixed_integer_points P')
    (hIsGreatest :
      ∀ (c : Fin n → ℝ) (h : Fin p → ℝ) (z : ℝ),
        IsGreatest (mixed_linear_objective c h '' S) z ↔
          IsGreatest (mixed_linear_objective c h '' P') z) :
    Perfect S P' :=
  { mixedIntegerSet_eq := hMixedIntegerSet
    isGreatest_iff := hIsGreatest }

/-- A relaxation is perfect exactly when its mixed-integer points equal `S` and it agrees
with `S` on the attained greatest values of every mixed linear objective. -/
theorem perfect_iff
    (S P' : Set (MixedRealPoint n p)) :
    Perfect S P' ↔
      S = mixed_integer_points P' ∧
        ∀ (c : Fin n → ℝ) (h : Fin p → ℝ) (z : ℝ),
          IsGreatest (mixed_linear_objective c h '' S) z ↔
            IsGreatest (mixed_linear_objective c h '' P') z := by
  constructor
  · intro hPerfect
    exact ⟨hPerfect.mixedIntegerSet_eq, hPerfect.isGreatest_iff⟩
  · rintro ⟨hMixedIntegerSet, hObjectives⟩
    exact Perfect.ofIff S P' hMixedIntegerSet hObjectives

/-- A rational system `A' x + G' y ≤ b'` is perfect for `S` when its nonnegative rational
mixed-polyhedron relaxation is a perfect formulation of `S`. -/
def PerfectRationalSystem
    (S : Set (MixedRealPoint n p))
    (A' : Matrix (Fin m') (Fin n) ℚ)
    (G' : Matrix (Fin m') (Fin p) ℚ)
    (b' : Fin m' → ℚ) : Prop :=
  Perfect S (nonnegative_rational_mixed_polyhedron A' G' b')

/-- A rational system is perfect for `S` exactly when its rational mixed-integer feasible set
equals `S` and its nonnegative relaxation agrees with `S` on the attained greatest values of
every mixed linear objective. -/
theorem perfectRationalSystem_iff
    (S : Set (MixedRealPoint n p))
    (A' : Matrix (Fin m') (Fin n) ℚ)
    (G' : Matrix (Fin m') (Fin p) ℚ)
    (b' : Fin m' → ℚ) :
    PerfectRationalSystem S A' G' b' ↔
      S = rationalMixedIntegerLinearSet A' G' b' ∧
        ∀ (c : Fin n → ℝ) (h : Fin p → ℝ) (z : ℝ),
          IsGreatest (mixed_linear_objective c h '' S) z ↔
            IsGreatest
              (mixed_linear_objective c h '' (nonnegative_rational_mixed_polyhedron A' G' b'))
              z := by
  rw [PerfectRationalSystem, perfect_iff, ← rationalMixedIntegerLinearSet_eq_mixed_integer_points]

end MixedIntegerFormulation
