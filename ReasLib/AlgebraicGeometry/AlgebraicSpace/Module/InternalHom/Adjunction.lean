/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.InternalHom
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationMonoidal
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Tensor.Bilinear
public import Mathlib.CategoryTheory.Adjunction.Basic

/-! # Tensor and local module morphisms -/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory Opposite AlgebraicGeometry
open SheafOfModules.RingedSite

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.privateInPublic true

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules.InternalHom

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.Modules.InternalHom
