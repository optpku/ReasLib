/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.ClosedImmersion
import StacksCheckRecall

open CategoryTheory
open AlgebraicGeometry
open Opposite
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

variable {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

/- Lemma 29.4.1: for a closed immersion `i : Z ⟶ X`, pushforward on quasicoherent
modules is exact and fully faithful, with essential image the modules annihilated by the
ideal sheaf cutting out `Z`. -/

end AlgebraicGeometry
