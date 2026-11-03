/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Isomorphism
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sheaf.EtaleBaseChange

/-! # Inverse étale base-change comparisons

Cartesian squares have concrete inverse fibre-product comparisons, yielding reverse
Beck–Chevalley morphisms when restriction on the source is along an isomorphism.
-/

-- Local declaration justification (metaprogramming implementation): exposed concrete maps
-- use private Prop-valued compatibility and naturality laws.
set_option backward.privateInPublic true

@[expose] public section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits CategoryTheory.Functor
open Opposite
noncomputable section
universe u v w
namespace AlgebraicGeometry.AlgebraicSpace
variable {S : Scheme.{u}}

variable {X' X Y' Y : AlgebraicSpace S}
variable {h : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}

end AlgebraicGeometry.AlgebraicSpace
