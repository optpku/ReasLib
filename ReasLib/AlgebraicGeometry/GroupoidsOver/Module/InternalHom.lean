/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.InternalHom.Adjunction
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Tensor
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.FlatBaseChange

/-! # Internal Hom and topology comparison for fppf modules -/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory Opposite
open SheafOfModules.RingedSite
open scoped TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} {X : GroupoidsOver S}

end AlgebraicGeometry.GroupoidsOver
