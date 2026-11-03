/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived
import StacksCheckRecall

@[expose] public section

open CategoryTheory DifferentialGradedCategory

universe u v w

variable {R : Type u} [CommRing R] (A : CochainDGAlgebra.{u, w} R)

/- Definition 22.22.2 (09KX): the derived category of `A` is the Verdier quotient of the
differential graded homotopy category by its acyclic objects. -/

/- The canonical quotient functor is a localization at quasi-isomorphisms. -/

/- Degree-zero homology descends canonically through the localization. -/

