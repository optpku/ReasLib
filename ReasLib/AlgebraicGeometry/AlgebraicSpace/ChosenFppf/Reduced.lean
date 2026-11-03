/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Properties
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChosenFppf

/-!
# Reduced algebraic spaces on a chosen big fppf site

A sheaf on `(Sch/S)_fppf` is a reduced algebraic space when it is an algebraic
space and admits a relatively étale locally surjective atlas from a sheafified
representable of a reduced object of the site.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology
open AlgebraicGeometry.ChosenBigFppfSite

noncomputable section

universe u v

namespace AlgebraicGeometry.ChosenBigFppfSite

end AlgebraicGeometry.ChosenBigFppfSite
