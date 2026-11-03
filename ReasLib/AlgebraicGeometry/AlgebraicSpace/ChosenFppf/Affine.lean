/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChosenFppf

/-!
# Affine algebraic spaces on a chosen big fppf site

A sheaf on `(Sch/S)_fppf` is an affine algebraic space when it is an algebraic
space isomorphic to the sheafified representable of an affine object of the
site.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology
open AlgebraicGeometry.ChosenBigFppfSite

noncomputable section

universe u v

namespace AlgebraicGeometry.ChosenBigFppfSite

namespace IsAffine

end IsAffine

end AlgebraicGeometry.ChosenBigFppfSite
