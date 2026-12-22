/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pushforward
public import ReasLib.AlgebraicGeometry.RingedSpace.Definition
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction

/-!
# Pushforward as a module over the pushed-forward structure sheaf

This file defines direct image with its natural module structure over the direct
image of the structure sheaf and restricts it to quasi-coherent modules.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory CategoryTheory.ObjectProperty
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {X S : Scheme.{u}}

namespace Modules

/-- Direct image of module sheaves, retaining the natural module structure over
the pushed-forward structure sheaf. -/
noncomputable def pushforwardAsModule (f : X ⟶ S) :
    X.Modules ⥤
      ringedSiteModuleCategory (Opens.grothendieckTopology S)
        ((TopCat.Sheaf.pushforward CommRingCat.{u} f.base).obj X.sheaf) :=
  SheafOfModules.pushforward
    (𝟙 (CategoryTheory.Sheaf.ringSheafOfComm (J := Opens.grothendieckTopology S)
      ((TopCat.Sheaf.pushforward CommRingCat.{u} f.base).obj X.sheaf)))

end Modules

namespace QCoh

namespace pushforwardAsModule

end pushforwardAsModule

namespace pushforwardAsModule

end pushforwardAsModule

end QCoh

end AlgebraicGeometry.Scheme
