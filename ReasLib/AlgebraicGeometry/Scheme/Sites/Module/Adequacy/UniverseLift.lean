/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.TensorExtension
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Underlying
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.Adequacy
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.AffineEvaluation

/-!
# Universe lifts for affine adequacy

This module collects universe lifts for modules, tensor extension and underlying
module data for module-valued functors, and the framework for adequacy and affine
evaluation on scheme sites.
-/

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry

universe u v

namespace ModuleValuedFunctor

end ModuleValuedFunctor

namespace SheafOfModules

variable {S : Scheme.{u}} {τ : StandardTopology}

end SheafOfModules
