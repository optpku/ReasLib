/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Module.Injective
public import Mathlib.LinearAlgebra.Prod

/-!
# Injective hulls of modules

`LinearMap.IsInjectiveHull` expresses that a map from a module into an
injective module is an embedding with essential range. Essentiality means that
every nonzero submodule of the target intersects the range nontrivially.
`LinearMap.IsInjectiveHull.of` constructs the predicate from these two conditions.
-/

@[expose] public section

universe u v w

/-- A linear map into an injective module is an injective hull when it is injective and
its range has nonzero intersection with every nonzero submodule of the target. -/
structure LinearMap.IsInjectiveHull
    {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
    {I : Type w} [AddCommGroup I] [Module R I] [Module.Injective R I]
    (f : M →ₗ[R] I) : Prop where
  injective : Function.Injective f
  essential : ∀ P : Submodule R I, P ≠ ⊥ → f.range ⊓ P ≠ ⊥

namespace LinearMap.IsInjectiveHull

/-- Construct an injective hull from injectivity and the essential-range criterion. -/
def of {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
    {I : Type w} [AddCommGroup I] [Module R I] [Module.Injective R I]
    {f : M →ₗ[R] I} (injective : Function.Injective f)
    (essential : ∀ P : Submodule R I, P ≠ ⊥ → f.range ⊓ P ≠ ⊥) :
    f.IsInjectiveHull := LinearMap.IsInjectiveHull.mk (f := f) injective essential

end LinearMap.IsInjectiveHull
