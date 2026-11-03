/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.HomologyMap.Bounds
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomology of mapping cones near a bound

The mapping cone converts an isomorphism-above and epimorphism-at condition on a cochain map into
cohomology vanishing.  This bridge is independent of projective lifting applications.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CochainComplex.MappingCone.Homology

variable {A : Type u} [Category.{v} A] [Abelian A]
variable {E L : CochainComplex A ℤ}

end CochainComplex.MappingCone.Homology
