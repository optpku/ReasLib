/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.MayerVietoris.Pushforward
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.EtaleBaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Pushforward.Shift
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.MayerVietoris
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Homotopy.Exact

/-! Relative Mayer–Vietoris triangles for derived module pushforward. -/

@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules CategoryTheory.Limits
open CategoryTheory.Functor CategoryTheory.Pretriangulated ComplexShape

noncomputable section
universe u
namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}}

-- The private transport proof occurs in the concrete public restriction map;
-- enable export elaboration here and at its use without publishing the name.

variable {U V X Y : AlgebraicSpace S} (f : X ⟶ Y) (j : U ⟶ X) [Etale j]
  (g : V ⟶ X) [Etale g]

-- The private composition isomorphism occurs in the concrete public connecting map;
-- enable export elaboration here and at its use without publishing the name.

end AlgebraicGeometry.AlgebraicSpace.Modules

