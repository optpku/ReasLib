/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Localization.Predicate
public import Mathlib.CategoryTheory.Shift.Linear
public import ReasLib.Algebra.Homology.DifferentialGradedModule.QuasiIso
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Triangulated
public import ReasLib.CategoryTheory.MorphismProperty.SaturatedMultiplicativeSystem
public import ReasLib.CategoryTheory.ObjectProperty.Localization.Triangulated.VerdierQuotient

/-!
# The Derived Category of a Differential Graded Algebra

For a cochain differential graded algebra `A`, this leaf owns the acyclic objects in the
homotopy category, their Verdier quotient, the localization functor, and the homology functors
descended through that localization.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits DifferentialGradedCategory
open scoped DifferentialGradedCategory

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra R}

namespace Homotopy

namespace Acyclic

end Acyclic

end Homotopy

namespace QuasiIso

end QuasiIso

namespace Derived

end Derived

end DifferentialGradedModule
