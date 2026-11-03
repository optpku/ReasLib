/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.InverseImage.Squares
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction

/-! # Actual small-index direct image for the existing lifted meromorphic sheaves

Only the meromorphic coefficients use their original u+1 lift. The module
pullback still has universe u. No large-site Ran existence is assumed.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.PullbackFactory
open Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.MeromorphicConstruction.SquareDirect

open Squares

variable {S : Scheme.{u}} (X : AlgebraicSpace S)

variable {X} {Y : AlgebraicSpace S} (f : X ⟶ Y)

end AlgebraicGeometry.AlgebraicSpace.MeromorphicConstruction.SquareDirect
