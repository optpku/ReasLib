/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.NormalCone

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {X Z : Scheme.{u}} (i : Z ⟶ X) [IsImmersion i]

section NormalCone

/- Definition 31.19.5 (1): The normal cone of an immersion `i : Z ⟶ X` is the relative
spectrum over `Z` of the total conormal algebra. -/

end NormalCone

section NormalBundle

/- Definition 31.19.5 (2): The normal bundle of an immersion `i : Z ⟶ X` is the relative
spectrum over `Z` of the symmetric algebra of its conormal sheaf. -/

end NormalBundle

end AlgebraicGeometry.Scheme
