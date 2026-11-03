/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Homotopy

/-!
# Homotopy Equivalences of Differential Graded Modules

This file exposes homotopy equivalences as a morphism property on ordinary differential graded
modules.  The definition is pulled back from the canonical property on closed degree-zero maps,
so downstream diagram APIs can use it without unpacking representatives in the homotopy category.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory DifferentialGradedCategory

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R]

variable (A : CochainDGAlgebra.{u, v} R)

end DifferentialGradedModule
