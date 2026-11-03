/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Graded.Limits
public import ReasLib.CategoryTheory.Preadditive.CompactObject

/-!
# Finite Projective Graded Modules

This leaf owns finite projectivity for the external graded right modules underlying differential
graded modules.  The condition is imposed in the category of graded `A`-modules, so it retains the
graded `A`-action rather than testing the homogeneous pieces only as modules over the ground ring.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R]
variable (A : CochainDGAlgebra.{u, v} R)

namespace Graded

namespace IsFiniteProjective

section

end

end IsFiniteProjective

end Graded

section

end

end DifferentialGradedModule
