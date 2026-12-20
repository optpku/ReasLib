/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Sites.Torsor.Basic

/-!
# Carrier isomorphisms of torsors

Equivariant isomorphisms of the underlying sheaves induce isomorphisms of torsors.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe w v u

namespace CategoryTheory.Sheaf.Torsor.Iso

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {G : Sheaf J GrpCat.{w}} {P Q : Torsor G}

/-- A torsor isomorphism induces the same forward and inverse maps on carrier sheaves. -/
def toCarrierIso (e : Torsor.Iso P Q) : P.carrier ≅ Q.carrier where
  hom := (@CategoryTheory.Iso.hom _ Torsor.category P Q e).hom
  inv := (@CategoryTheory.Iso.inv _ Torsor.category P Q e).hom
  hom_inv_id := congrArg (fun f : Torsor.Hom P P ↦ f.hom)
    (@CategoryTheory.Iso.hom_inv_id _ Torsor.category P Q e)
  inv_hom_id := congrArg (fun f : Torsor.Hom Q Q ↦ f.hom)
    (@CategoryTheory.Iso.inv_hom_id _ Torsor.category P Q e)

end CategoryTheory.Sheaf.Torsor.Iso
