/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Point
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections.Restriction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Composition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Base change for associated module sheaves

Pulling an associated module sheaf back along a morphism of ringed spaces amounts to extending
its scalars along the induced map on global sections.  The primary API is functorial; objectwise
isomorphisms are exposed as its components.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Module.Associated

variable {X Y : RingedSpace.{u}} {R : Type u} [CommRing R]

namespace BaseChange

/-- The scalar map induced by `g : Y ⟶ X` after a chosen map into `Γ(X, O_X)`. -/
@[stacks 01BJ "base-change scalar map"]
noncomputable abbrev hom (g : Y ⟶ X) (alpha : R →+* X.globalSectionsRing) :
    R →+* Y.globalSectionsRing :=
  ((SheafedSpace.Γ.map g.op).hom).comp alpha

/-- Extension of scalars along the global-sections map induced by `g`. -/
@[stacks 01BJ "base-change module functor"]
noncomputable abbrev functor (g : Y ⟶ X) (alpha : R →+* X.globalSectionsRing) :
    ModuleCat.{u} R ⥤ ModuleCat.{u} Y.globalSectionsRing :=
  ModuleCat.extendScalars (hom g alpha)

/-- The module obtained by extending scalars along the global-sections map induced by `g`. -/
@[stacks 01BJ "base-change module"]
noncomputable abbrev obj (g : Y ⟶ X) (alpha : R →+* X.globalSectionsRing)
    (M : ModuleCat.{u} R) : ModuleCat.{u} Y.globalSectionsRing :=
  (functor g alpha).obj M

end BaseChange

namespace functor

end functor

namespace obj

end obj

end AlgebraicGeometry.RingedSpace.Module.Associated
