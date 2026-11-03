/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.ChosenPresentation
public import ReasLib.AlgebraicGeometry.Scheme.Sites.ChosenPresentation.Size
public import ReasLib.CategoryTheory.Sites.SheafifiedRepresentable

/-!
# Fixed-site presentation conditions

The fixed-site presentation condition for sheaves on a chosen big fppf site.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology

noncomputable section

universe u v

namespace AlgebraicGeometry.ChosenBigFppfSite

namespace IsCoequalizerOfRepresentables

end IsCoequalizerOfRepresentables

end AlgebraicGeometry.ChosenBigFppfSite
