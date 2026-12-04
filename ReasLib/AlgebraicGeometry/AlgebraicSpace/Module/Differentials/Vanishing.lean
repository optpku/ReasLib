/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Differentials

/-!
# Imports for vanishing of relative differentials

This module re-exports the relative differentials framework and the definitions of
immersions, open immersions, and closed immersions of algebraic spaces. It also re-exports
the categorical theory of zero objects used to express vanishing of a sheaf of modules.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom

end AlgebraicGeometry.AlgebraicSpace.Hom
