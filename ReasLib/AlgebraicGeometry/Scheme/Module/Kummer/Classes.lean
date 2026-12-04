/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Kummer.Pairs

/-!
# Kummer classes

This module re-exports the Kummer pairs module and reserves the
`AlgebraicGeometry.Scheme.Modules.Kummer.Classes` namespace for classes over a
scheme. The namespace currently contains no class constructions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry RingedSpace
open scoped MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.Kummer

namespace Classes

variable {S : Scheme.{u}} {n : ℕ}

end Classes

end AlgebraicGeometry.Scheme.Modules.Kummer
