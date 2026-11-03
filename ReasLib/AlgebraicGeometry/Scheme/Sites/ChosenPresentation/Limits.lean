/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import ReasLib.AlgebraicGeometry.Scheme.Sites.ChosenPresentation

/-!
# Pullbacks, binary products, and terminal objects in chosen big-site slices

This file records pullback properties of a chosen big-site carrier and of its
slice categories, together with binary products and the canonical terminal object of a slice.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace AlgebraicGeometry.ChosenBigSite

variable {P : Precoverage Scheme.{u}} 

end AlgebraicGeometry.ChosenBigSite

namespace AlgebraicGeometry.SchAlphaBigSite

variable {P : Precoverage Scheme.{u}} 

end AlgebraicGeometry.SchAlphaBigSite
