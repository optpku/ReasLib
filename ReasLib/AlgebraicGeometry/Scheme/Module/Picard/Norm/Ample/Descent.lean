/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Norm.Ample
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Norm.FiniteLocallyFree
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Norm.FunctionField
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Norm.Reduction
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteLocallyFree.Operations
public import ReasLib.AlgebraicGeometry.Scheme.Normal
import Mathlib.Tactic.CrossRefAttribute

/-!
# Descent of ample invertible modules along finite surjections

This file owns the standard applications of finite-morphism norms to descent of ample invertible
modules.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.HasAmpleInvertibleModule

end AlgebraicGeometry.Scheme.Modules.HasAmpleInvertibleModule
