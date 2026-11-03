/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.ModuleAdjunction
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.TwoMorphism.Square
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Thickening

/-!
# Comparison maps along a morphism of thickenings of ringed topoi

A morphism of thickenings is a commutative square of ringed topoi whose horizontals are
thickenings. The canonical transport maps identify the associated inverse-image modules.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open Sheaf.InternalModule
open SheafOfModules.ChangeOfRings

noncomputable section

universe u₀ v₀ u₁ v₁ u₂ v₂ u₃ v₃ uZ vZ w

namespace RingedSite.ToposHom

end RingedSite.ToposHom

namespace RingedSite.ToposHom.Thickening

section IdealMap

end IdealMap

section SourceIdealMap

end SourceIdealMap

end RingedSite.ToposHom.Thickening
