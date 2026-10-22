module

public import Mathlib.SetTheory.Cardinal.Basic

@[expose] public section

universe u v

namespace Cardinal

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

end
