/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor
public import Mathlib.Algebra.Category.ModuleCat.Descent

/-!
# Flat base change for module-valued functors

For an algebra map `B → B'`, the semilinear transition from `G(B)` to
`G(B')` corresponds by the extension–restriction of scalars adjunction to a
`B'`-linear map from `B' ⊗[B] G(B)` to `G(B')`.
`ModuleValuedFunctor.HasFlatBaseChange` requires this comparison to be an
isomorphism for every flat algebra map.

## References

* Johan de Jong and the Stacks Project contributors, *The Stacks Project*,
  Adequate Modules, [Adequate functors](https://stacks.math.columbia.edu/tag/06US).
-/

@[expose] public section

open CategoryTheory RingHom

universe u

namespace ModuleValuedFunctor

variable {A : CommRingCat.{u}} {F G : ModuleValuedFunctor.{u, u} A}

/-- A module-valued functor has flat base change when its canonical extension-of-scalars map is an
isomorphism for every flat morphism of algebras. -/
def HasFlatBaseChange (G : ModuleValuedFunctor.{u, u} A) : Prop :=
  ∀ {B B' : Under A} (f : B ⟶ B'), Flat f.right.hom →
    IsIso (((ModuleCat.extendRestrictScalarsAdj f.right.hom).homEquiv
      (G.obj B) (G.obj B')).symm (G.map f))

end ModuleValuedFunctor

