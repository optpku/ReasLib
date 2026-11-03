/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.CategoryTheory.Yoneda
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Reduced
public import ReasLib.AlgebraicGeometry.Scheme.Reduction.Over
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.SheafifyYoneda
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChosenFppf.Reduced

/-! Affine-stage reduction for formal algebraic spaces. -/

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology
open CategoryTheory.Functor
open AlgebraicGeometry.ChosenBigFppfSite
open Opposite
noncomputable section
universe u v
namespace AlgebraicGeometry
namespace IsAffineFormalAlgebraicSpace

end IsAffineFormalAlgebraicSpace
end AlgebraicGeometry
