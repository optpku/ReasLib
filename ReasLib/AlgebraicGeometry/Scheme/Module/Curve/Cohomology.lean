/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve

/-!
# Cohomology of invertible modules on proper curves

This file records existence results for invertible modules with prescribed low-degree
cohomology on proper curves over algebraically closed fields.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

section

variable {k : Type u} [Field k] [IsAlgClosed k]
variable (X : Over (Spec (CommRingCat.of k))) [Curve X] [IsProper X.hom]

end

end AlgebraicGeometry.Scheme.Modules
