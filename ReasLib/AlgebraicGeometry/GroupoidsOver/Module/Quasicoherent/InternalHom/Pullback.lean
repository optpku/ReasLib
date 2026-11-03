/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.InternalHom.Pullback
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Pullback.EtaleRestriction
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.InternalHom.FinitePresentation
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.Coreflector.Pullback

/-! # Flat pullback of quasi-coherent internal Hom -/

@[expose] public section

open CategoryTheory CategoryTheory.ObjectProperty
open SheafOfModules.RingedSite
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} {X Y : GroupoidsOver S}

namespace QCoh

end QCoh

end AlgebraicGeometry.GroupoidsOver
