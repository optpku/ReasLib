/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Logic/Equiv/Defs.lean
-/

module

public import Mathlib.Logic.Equiv.Defs

/-! # Fibres of product projections
-/

@[expose] public section

/-- The fibre of the second projection `α × β → β` over `y : β` is in bijection with `α`. -/
@[simps] def Equiv.fiberSnd (α : Type*) {β : Type*} (y : β) : α ≃ { p : α × β // p.2 = y } where
  toFun x := ⟨(x, y), rfl⟩
  invFun p := p.1.1
  left_inv := by grind
  right_inv := by grind
