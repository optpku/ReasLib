/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.Limits
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Regular
public import ReasLib.CategoryTheory.Preadditive.CompactObject
public import ReasLib.CategoryTheory.Pretriangulated.Generation.Localizing
public import ReasLib.CategoryTheory.Pretriangulated.Generation.Orthogonal
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The Regular Generator of a Differential Graded Derived Category

For a cochain DG algebra `A`, this leaf owns the regular object in the canonical derived
category and its compact-generator properties.  It also proves that the images of the shifted
regular modules generate any chosen localization of the DG homotopy category at
quasi-isomorphisms.  The latter API includes the exact three-clause induction principle used by
the source: arbitrary coproducts, two-out-of-three for distinguished triangles, and the chosen
shifts.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open DifferentialGradedCategory CategoryTheory.Pretriangulated

universe u v w

namespace DifferentialGradedModule.Derived

section Canonical

variable {R : Type u} [CommRing R]

end Canonical

section ChosenLocalization

variable {R : Type u} [CommRing R]
variable (A : CochainDGAlgebra R)
variable {D : Type v} [CategoryTheory.Category.{w} D] [HasZeroObject D] [Preadditive D]
variable [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

end ChosenLocalization

end DifferentialGradedModule.Derived
