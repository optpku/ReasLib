/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.CategoryTheory.FiberedCategory.Fibered

/-!
# Criteria for fibred functors

This module exposes reusable characterizations of mathlib's canonical `Functor.IsFibered`
predicate without introducing a parallel owner.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory
namespace Functor

variable {𝒞 : Type u₁} {𝒮 : Type u₂} [Category.{v₁} 𝒞] [Category.{v₂} 𝒮]

/- Proof strategy: use the canonical identity-functor hom-lift witness. A competing lift over
`g ≫ f` is that composite itself, and its unique factor through `f` is `g`. -/

/- Proof strategy: lift `f : R ⟶ T` by `f` itself and apply `IsStronglyCartesian.id f`. -/

/- The reusable mathlib owner is `Functor.IsFibered`;
`CategoryTheory.IsPreFibered.exists_isCartesian` and
`Functor.IsFibered.isStronglyCartesian_of_isCartesian` give the forward source criterion, while
`Functor.IsFibered.of_exists_isStronglyCartesian` gives the converse. The theorem below exposes
that criterion without a parallel fibredness predicate. Writing `f : V ⟶ p.obj x` makes the
source object `U` definitionally `p.obj x`; an arbitrary equality `p.obj x = U` is recovered by
the endpoint transport built into `Functor.IsHomLift`. This form supports downstream conversion in
both directions. -/

/- Proof strategy: forward, obtain a cartesian lift from
`IsPreFibered.exists_isCartesian p rfl f` and upgrade it with
`IsFibered.isStronglyCartesian_of_isCartesian`; backward, apply
`IsFibered.of_exists_isStronglyCartesian` directly to the stated family of lifts. -/

end Functor
end CategoryTheory
