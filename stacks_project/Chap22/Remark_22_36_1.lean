/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Homotopy.KProjective
import StacksCheckRecall

@[expose] public section

open CategoryTheory DifferentialGradedCategory

universe u v

variable {R : Type u} [CommRing R]
variable (A : CochainDGAlgebra.{u, v} R)

/-!
# Remark 22.36.1 (09R0)

For right modules over a differential graded algebra, the full subcategory defined by bijectivity
of outgoing Hom sets under `Derived.Q` is the intrinsic K-projective object property.  Its
triangulated and retract closure is inherited from the reusable orthogonal API.
-/

