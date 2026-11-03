/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FieldFiber
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Pullback.Equality

/-!
# Derived fibre and base-change pullbacks

For a morphism `f : X ⟶ Y` of algebraic spaces, derived pullback of an object
of `D(𝒪_X)` to a field-valued fibre `X_y` or to a base change `X_V` is derived
pullback along the first projection of the corresponding fibre product.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.ModuleDerived

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

/-- The canonical map `X_{V'} ⟶ X_V` induced by a morphism `V' ⟶ V` over `Y`. -/
def baseChangeSpaceMap (f : X ⟶ Y) {V V' : AlgebraicSpace S} {g : V ⟶ Y}
    {g' : V' ⟶ Y} (φ : V' ⟶ V) (hφ : φ ≫ g = g') :
    Limits.pullback f g' ⟶ Limits.pullback f g :=
  Limits.pullback.lift (Limits.pullback.fst f g') (Limits.pullback.snd f g' ≫ φ)
    ((Limits.pullback.condition).trans
      ((congrArg (fun k ↦ Limits.pullback.snd f g' ≫ k) hφ.symm).trans
        (Category.assoc (Limits.pullback.snd f g') φ g).symm))

end AlgebraicGeometry.AlgebraicSpace.ModuleDerived
