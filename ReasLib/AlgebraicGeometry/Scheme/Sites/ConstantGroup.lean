/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ConstantGroup
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Extension.Standard.Sheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Small
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.PullbackSections
public import ReasLib.CategoryTheory.Sites.Sheafification.Map
public import Mathlib.CategoryTheory.Sites.ConstantSheaf

/-!
# Constant groups and constant sheaves on scheme sites

This module gathers constant groups in algebraic geometry and constant sheaves on sites.
It also re-exports small standard scheme sites and tools for extending sheaves from finite
affine covers, forming pullback sections of modules, and applying sheafification to maps.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry
open scoped AlgebraicGeometry CategoryTheory MonObj MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
