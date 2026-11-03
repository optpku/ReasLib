/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Diagonal
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry Opposite
open FiberedCategoryOver.Groupoids
open CategoryTheory.FiberedCategoryOver.Groupoids.Hom.diagonal
open CategoryTheory.Limits
open scoped Bicategory

noncomputable section

universe u

/- 101.3.3.1: The diagonal base change along a Yoneda triple is the fibre square
of Isom sheaves over the test scheme. -/

