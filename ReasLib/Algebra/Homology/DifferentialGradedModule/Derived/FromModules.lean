/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The canonical functor from differential graded modules to the derived category

This leaf owns the composite of passage to homotopy classes with Verdier localization.  Keeping
this functor independent of limits lets constructions such as delta functors depend only on the
derived-category foundation they actually use.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory DifferentialGradedCategory

namespace DifferentialGradedModule.Derived

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, w} R}

end DifferentialGradedModule.Derived
