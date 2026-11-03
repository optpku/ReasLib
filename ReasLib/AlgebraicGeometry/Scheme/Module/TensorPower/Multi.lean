/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.TensorPower
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent

/-!
# Finite families of tensor twists

This leaf packages the ordered tensor product of integral powers of a finite
family of invertible scheme modules.  It is independent of intersection
theory and can therefore be reused by Hilbert-polynomial and section-ring
arguments.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.TensorPower

variable {X : Scheme.{u}}

end AlgebraicGeometry.Scheme.Modules.TensorPower
