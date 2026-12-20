/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Algebra/Algebra/Equiv.lean
-/

module

public import Mathlib.Algebra.Algebra.Equiv

/-! # Algebra isomorphisms -/

@[expose] public section

namespace AlgEquiv
variable {R S : Type*} [CommSemiring R] [Semiring S] [Algebra R S] (e e₁ e₂ : S ≃ₐ[R] S)

/-- The underlying `R`-linear map of a composition of `R`-algebra equivalences is the
composition of the underlying linear maps. -/
@[simp] theorem mul_toLinearMap : (e₁ * e₂).toLinearMap = e₁.toLinearMap * e₂.toLinearMap := rfl

/-- The function underlying `e.toLinearMap` agrees with `e` itself. -/
@[simp] theorem coe_toLinearMap : ⇑e.toLinearMap = ⇑e := rfl

end AlgEquiv
