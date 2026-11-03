/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.Characterization
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent

/-!
# Finite generation from ampleness

This file records finite tensor-power presentations of coherent modules by powers of an ample
invertible module.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.IsAmple

variable {X : Scheme.{u}}

end AlgebraicGeometry.Scheme.Modules.IsAmple
