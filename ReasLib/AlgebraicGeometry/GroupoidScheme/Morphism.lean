/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme

/-!
# Morphisms of groupoid schemes

This module records the condition that a morphism of groupoid schemes is the identity on
objects relative to a specified equality of their object schemes.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.GroupoidScheme.Hom

/-- A groupoid-scheme morphism is identity on objects relative to `hU` when its object
component is the equality-induced morphism. -/
def IsIdentityOnObjects {S : Scheme.{u}} {G H : GroupoidScheme S}
    (f : Hom G H) (hU : G.U = H.U) : Prop :=
  f.obj = eqToHom hU

namespace IsIdentityOnObjects

end IsIdentityOnObjects

end AlgebraicGeometry.GroupoidScheme.Hom
