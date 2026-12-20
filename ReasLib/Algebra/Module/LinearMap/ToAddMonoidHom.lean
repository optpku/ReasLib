/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Algebra/Module/LinearMap/Defs.lean
-/

module

public import Mathlib.Algebra.Module.LinearMap.Defs

/-! # `LinearMap.toAddMonoidHom` is additive

Two `rfl` lemmas pushing `LinearMap.toAddMonoidHom` through `0` and `+`.

Mathlib bundles the same content as `LinearMap.toAddMonoidHom'`, the additive monoid hom
`(M →ₛₗ[σ₁₂] M₂) →+ (M →+ M₂)`, from which these are `map_zero` and `map_add`. Only the zero rule is registered for simplification.
-/

@[expose] public section

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module R N]

@[simp]
theorem LinearMap.zero_toAddMonoidHom : (0 : M →ₗ[R] N).toAddMonoidHom = 0 := rfl

theorem LinearMap.add_toAddMonoidHom (f g : M →ₗ[R] N) :
    (f + g).toAddMonoidHom = f.toAddMonoidHom + g.toAddMonoidHom := rfl
