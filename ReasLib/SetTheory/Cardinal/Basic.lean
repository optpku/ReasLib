/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/SetTheory/Cardinal/Basic.lean
-/

module

public import Mathlib.SetTheory.Cardinal.Basic

/-!
# Cardinal comparison and countability

Equivalences and injections characterize equality and comparison of
cardinalities, with universe lifts allowing types from different universes
to be compared. The cardinal `ℵ₀` characterizes equivalence with `ℕ`.

For a set, equivalence of its subtype with `Fin n` expresses that it has
exactly `n` elements. Equivalence with `ℕ` expresses countable infinitude.
These descriptions give the usual finiteness and countability predicates.
Cantor's theorem gives a strict cardinal inequality between a type and its
powerset and rules out a surjection onto the powerset.
-/

@[expose] public section

universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}

namespace Cardinal

/-- A type has cardinality at least one precisely when it is inhabited. -/
@[simp] theorem one_le_iff_nonempty (α : Type*) : 1 ≤ #α ↔ Nonempty α :=
  Cardinal.one_le_iff_ne_zero.trans Cardinal.mk_ne_zero_iff

/-- The cardinality of an inhabited type is at least one. -/
theorem one_le (α : Type*) [Nonempty α] : 1 ≤ #α :=
  (one_le_iff_nonempty α).mpr inferInstance

/-- There is an injection from one type to another, but no equivalence between them,
if and only if their lifted cardinalities are strictly ordered. -/
theorem exists_injective_and_not_equiv_iff_lift_mk_lt {A : Type u} {B : Type v} :
    ((∃ f : A → B, Function.Injective f) ∧ ¬ Nonempty (A ≃ B)) ↔
      Cardinal.lift.{v, u} (Cardinal.mk A) < Cardinal.lift.{u, v} (Cardinal.mk B) := by
  constructor
  · rintro ⟨⟨f, hf⟩, hNe⟩
    have hLe := Cardinal.lift_mk_le'.2 ⟨⟨f, hf⟩⟩
    have hNe' :
        Cardinal.lift.{v, u} (Cardinal.mk A) ≠
          Cardinal.lift.{u, v} (Cardinal.mk B) := by
      intro hEq
      exact hNe (Cardinal.lift_mk_eq'.1 hEq)
    exact lt_of_le_of_ne hLe hNe'
  · intro hLt
    rcases Cardinal.lift_mk_le'.1 (le_of_lt hLt) with ⟨e⟩
    refine ⟨⟨e, e.injective⟩, ?_⟩
    intro hSame
    exact (ne_of_lt hLt) (Cardinal.lift_mk_eq'.2 hSame)

/-- A type is equivalent to the natural numbers if and only if its cardinality is ℵ₀. -/
theorem nonempty_equiv_nat_iff {A : Type u} :
    Nonempty (A ≃ ℕ) ↔ Cardinal.mk A = Cardinal.aleph0 := by
  constructor
  · rintro ⟨e⟩
    have e' : A ≃ ULift.{u, 0} ℕ :=
      e.trans (Equiv.ulift.symm : ℕ ≃ ULift.{u, 0} ℕ)
    have h : Cardinal.mk A = Cardinal.mk (ULift.{u, 0} ℕ) := Cardinal.mk_congr e'
    exact h.trans (Cardinal.mk_uLift (α := ℕ))
  · intro h
    have h' : Cardinal.mk A = Cardinal.mk (ULift.{u, 0} ℕ) :=
      h.trans (Cardinal.mk_uLift (α := ℕ)).symm
    have h'' :
        Cardinal.lift (Cardinal.mk A) =
          Cardinal.lift (Cardinal.mk (ULift.{u, 0} ℕ)) := congrArg Cardinal.lift h'
    have hEquiv : Nonempty (A ≃ ULift.{u, 0} ℕ) :=
      (Cardinal.lift_mk_eq' (α := A) (β := ULift.{u, 0} ℕ)).1 h''
    rcases hEquiv with ⟨e⟩
    exact ⟨e.trans (Equiv.ulift : ULift.{u, 0} ℕ ≃ ℕ)⟩

end Cardinal

/-- A type is finite or equivalent to the natural numbers if and only if it is countable. -/
theorem finite_or_nonempty_equiv_nat_iff_countable {A : Type u} :
    (Finite A ∨ Nonempty (A ≃ ℕ)) ↔ Countable A := by
  rw [← Cardinal.lt_aleph0_iff_finite, Cardinal.nonempty_equiv_nat_iff,
    ← le_iff_lt_or_eq, Cardinal.mk_le_aleph0_iff]

/-- Two types have the same cardinality when they are equivalent. -/

def sameCardinality (A : Type u) (B : Type v) : Prop :=
  Nonempty (A ≃ B)

/-- Same cardinality is characterized by equality of universe-lifted cardinalities. -/

theorem sameCardinality_iff_cardinal_eq {A : Type u} {B : Type v} :
    sameCardinality A B ↔
      Cardinal.lift.{v, u} (Cardinal.mk A) = Cardinal.lift.{u, v} (Cardinal.mk B) := by
  simpa [sameCardinality] using (Cardinal.lift_mk_eq' (α := A) (β := B)).symm

/-- The cardinality class of a type consists of all types equivalent to it. -/

def cardinalityClass (A : Type u) : Set (Type u) :=
  {B | sameCardinality A B}

/-- A set has cardinality `n` when its subtype is equivalent to `Fin n`. -/

def elementCollectionCardEq (A : Set α) (n : ℕ) : Prop :=
  Nonempty ((Subtype A) ≃ Fin n)

/-- A set is finite when its subtype is equivalent to `Fin n` for some natural number. -/

abbrev finiteElementCollection (A : Set α) : Prop :=
  ∃ n, elementCollectionCardEq (A := A) n

/-- The explicit finite-set predicate agrees with `Set.Finite`. -/

theorem finiteElementCollection_iff_setFinite {A : Set α} :
    finiteElementCollection (A := A) ↔ Set.Finite A := by
  constructor
  · rintro ⟨n, ⟨e⟩⟩
    refine (Set.finite_def).2 ?_
    exact ⟨Fintype.ofEquiv (Fin n) e.symm⟩
  · intro h
    classical
    rcases (Set.finite_def).1 h with ⟨inst⟩
    let _ : Fintype (Subtype A) := inst
    rcases (Finite.exists_equiv_fin (Subtype A)) with ⟨n, ⟨e⟩⟩
    exact ⟨n, ⟨e⟩⟩

/-- A set is infinite when it is not finite. -/

abbrev infiniteElementCollection (A : Set α) : Prop :=
  ¬ finiteElementCollection (A := A)

/-- The explicit infinite-set predicate agrees with `Set.Infinite`. -/

theorem infiniteElementCollection_iff_setInfinite {A : Set α} :
    infiniteElementCollection (A := A) ↔ Set.Infinite A := by
  constructor
  · intro hInfColl
    change ¬ Set.Finite A
    intro hFinite
    exact hInfColl ((finiteElementCollection_iff_setFinite).2 hFinite)
  · intro hInfinite
    change ¬ Set.Finite A at hInfinite
    intro hFinColl
    exact hInfinite ((finiteElementCollection_iff_setFinite).1 hFinColl)

/-- One type has cardinality at most another when an injection exists between them. -/

def cardinalLe (A : Type u) (B : Type v) : Prop :=
  ∃ f : A → B, Function.Injective f

/-- The injection predicate is characterized by the corresponding cardinal inequality. -/

theorem cardinalLe_iff {A : Type u} {B : Type v} :
    cardinalLe A B ↔ Cardinal.lift.{v, u} (Cardinal.mk A) ≤ Cardinal.lift.{u, v} (Cardinal.mk B) :=
  by
  constructor
  · rintro ⟨f, hf⟩
    exact (Cardinal.lift_mk_le').2 ⟨⟨f, hf⟩⟩
  · intro h
    rcases (Cardinal.lift_mk_le').1 h with ⟨e⟩
    exact ⟨e, e.injective⟩

/-- Strict cardinal comparison means an injection exists but no equivalence does. -/

def cardinalLt (A : Type u) (B : Type v) : Prop :=
  cardinalLe A B ∧ ¬ sameCardinality A B

/-- The strict cardinal predicate is characterized by strict cardinal inequality. -/

theorem cardinalLt_iff {A : Type u} {B : Type v} :
    cardinalLt A B ↔ Cardinal.lift.{v, u} (Cardinal.mk A) < Cardinal.lift.{u, v} (Cardinal.mk B) :=
  by
  constructor
  · rintro ⟨hLe, hNe⟩
    have hLe' := (cardinalLe_iff (A := A) (B := B)).1 hLe
    have hNe' :
        Cardinal.lift.{v, u} (Cardinal.mk A) ≠
          Cardinal.lift.{u, v} (Cardinal.mk B) := by
      intro hEq
      apply hNe
      exact (sameCardinality_iff_cardinal_eq (A := A) (B := B)).2 hEq
    exact lt_of_le_of_ne hLe' hNe'
  · intro hLt
    have hLe' :
        Cardinal.lift.{v, u} (Cardinal.mk A) ≤
          Cardinal.lift.{u, v} (Cardinal.mk B) :=
      le_of_lt hLt
    have hNe' :
        Cardinal.lift.{v, u} (Cardinal.mk A) ≠
          Cardinal.lift.{u, v} (Cardinal.mk B) :=
      ne_of_lt hLt
    refine ⟨(cardinalLe_iff (A := A) (B := B)).2 hLe', ?_⟩
    intro hSame
    apply hNe'
    exact (sameCardinality_iff_cardinal_eq (A := A) (B := B)).1 hSame

/-- A set is countably infinite when its subtype is equivalent to the natural numbers. -/

def countablyInfiniteElementCollection (A : Set α) : Prop :=
  Nonempty ((Subtype A) ≃ ℕ)

/-- A set is countably infinite exactly when its subtype has cardinality ℵ₀. -/
theorem countablyInfiniteElementCollection_iff_cardinal_eq_nat {A : Set α} :
    countablyInfiniteElementCollection (A := A) ↔ Cardinal.mk (Subtype A) = Cardinal.aleph0 := by
  constructor
  · rintro ⟨e⟩
    have e' : Subtype A ≃ ULift.{u, 0} ℕ :=
      e.trans (Equiv.ulift.symm : ℕ ≃ ULift.{u, 0} ℕ)
    have h : Cardinal.mk (Subtype A) = Cardinal.mk (ULift.{u, 0} ℕ) := Cardinal.mk_congr e'
    exact h.trans (Cardinal.mk_uLift (α := ℕ))
  · intro h
    have h' : Cardinal.mk (Subtype A) = Cardinal.mk (ULift.{u, 0} ℕ) :=
      h.trans (Cardinal.mk_uLift (α := ℕ)).symm
    have h'' :
        Cardinal.lift (Cardinal.mk (Subtype A)) =
          Cardinal.lift (Cardinal.mk (ULift.{u, 0} ℕ)) := congrArg Cardinal.lift h'
    have hEquiv : Nonempty (Subtype A ≃ ULift.{u, 0} ℕ) :=
      (Cardinal.lift_mk_eq' (α := Subtype A) (β := ULift.{u, 0} ℕ)).1 h''
    rcases hEquiv with ⟨e⟩
    exact ⟨e.trans (Equiv.ulift : ULift.{u, 0} ℕ ≃ ℕ)⟩

/-- A set is countable when it is finite or bijective with the natural numbers. -/
def countableElementCollection (A : Set α) : Prop :=
  finiteElementCollection (A := A) ∨ countablyInfiniteElementCollection (A := A)

/-- A set is uncountable when it is not countable. -/
def uncountableElementCollection (A : Set α) : Prop :=
  ¬ countableElementCollection (A := A)

/-- The finite-or-Nat-equivalent set predicate agrees with Set.Countable. -/
theorem countableElementCollection_iff_setCountable {A : Set α} :
    countableElementCollection (A := A) ↔ Set.Countable A := by
  constructor
  · intro h
    rcases h with h | h
    · exact (finiteElementCollection_iff_setFinite).1 h |>.countable
    · rcases h with ⟨e⟩
      have : Countable (Subtype A) := Countable.of_equiv ℕ e.symm
      exact (Set.countable_coe_iff).1 this
  · intro h
    by_cases hfinite : Set.Finite A
    · left
      exact (finiteElementCollection_iff_setFinite).2 hfinite
    · right
      have hcount : Countable (Subtype A) := (Set.countable_coe_iff).2 h
      have hInfSet : Set.Infinite A := by
        change ¬ Set.Finite A
        exact hfinite
      have hInf : Infinite (Subtype A) := (Set.infinite_coe_iff).2 hInfSet
      classical
      let _ : Countable (Subtype A) := hcount
      let _ : Infinite (Subtype A) := hInf
      exact (nonempty_equiv_of_countable (α := Subtype A) (β := ℕ))

/-- The uncountable set predicate agrees with negated Set.Countable. -/
theorem uncountableElementCollection_iff_not_setCountable {A : Set α} :
    uncountableElementCollection (A := A) ↔ ¬ Set.Countable A := by
  simp [uncountableElementCollection, countableElementCollection_iff_setCountable]

/-- Cantor's theorem: every type has strictly smaller cardinality than its powerset. -/
theorem cantor_cardinal_lt (A : Type u) : Cardinal.mk A < Cardinal.mk (Set A) := by
  simpa [Cardinal.mk_set] using (Cardinal.cantor (Cardinal.mk A))

end
