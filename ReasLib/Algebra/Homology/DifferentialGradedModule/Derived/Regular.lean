/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.Generator
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.Hom
public import ReasLib.CategoryTheory.Shift.ShiftedHom.Equiv
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Self-Extensions of the Regular Derived DG Module

The cohomology of a cochain differential graded algebra is canonically the shifted self-Hom of
its regular object in the derived category.  This leaf exposes the comparison map independently
of any tensor realization, together with the bijectivity and bundled-equivalence interfaces used
by derived Morita arguments.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory

namespace DifferentialGradedModule.Derived

variable {R : Type u} [CommRing R]

end DifferentialGradedModule.Derived
