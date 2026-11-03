/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Thickening.Flat
public import ReasLib.AlgebraicGeometry.RingedSpace.Modules.InfinitesimalExtension

/-!
# Flat lifts of modules along first-order thickenings

Flat lifts are modules flat over the thickened base, equipped with a specified
isomorphism from their reduction. Compatible isomorphisms define their classes,
and the ideal action gives their associated infinitesimal extensions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open AlgebraicGeometry.RingedSpace
open AlgebraicGeometry.RingedSpace (Modules)
open AlgebraicGeometry.RingedSpace.Hom
open AlgebraicGeometry.RingedSpace.Modules
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Modules

variable {X X' : RingedSpace.{u}} (i : X ⟶ X') [IsFirstOrderThickening i] (F : X.Modules)

end AlgebraicGeometry.RingedSpace.Modules

namespace AlgebraicGeometry.RingedSpace.Thickening.Hom

namespace FlatLift

variable {T U : Thickening.{u}} [IsFirstOrderThickening T.hom] [IsFirstOrderThickening U.hom]

namespace Hom

variable {g : T ⟶ U} {F : T.left.Modules}

end Hom

variable {g : T ⟶ U} {F : T.left.Modules}

namespace IsomorphismClass

end IsomorphismClass

end FlatLift

end AlgebraicGeometry.RingedSpace.Thickening.Hom
