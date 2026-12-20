/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.HomFunctor

/-!
# Space-level Hom pairs of quasi-coherent modules

A Hom pair over an algebraic space `T` over `S` consists of a morphism
`h : T ⟶ B` and an
`𝒪_{X_T}`-module map `F_T ⟶ G_T` on the chosen pullback `X ×_{B,h} T`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}} {X B : AlgebraicSpace S}

/-- The canonical map `X_{T'} ⟶ X_T` induced by a morphism `a : T' ⟶ T` over `B`. -/
def spaceBaseChangeMap {T T' : AlgebraicSpace S} (f : X ⟶ B) (h : T ⟶ B)
    (a : T' ⟶ T) : Limits.pullback f (a ≫ h) ⟶ Limits.pullback f h :=
  Limits.pullback.map f (a ≫ h) f h (𝟙 X) a (𝟙 B)
    ((Category.comp_id f).trans (Category.id_comp f).symm)
    (Category.comp_id (a ≫ h))

namespace SpaceHom

end SpaceHom

end AlgebraicGeometry.AlgebraicSpace.Modules
