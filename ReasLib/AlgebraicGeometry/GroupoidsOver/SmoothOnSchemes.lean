/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.SchemeBaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import ReasLib.CategoryTheory.Fibered.RelativelyRepresentable.BaseChange

/-!
# Smooth morphisms from schemes to categories fibred in groupoids

A morphism from a scheme slice is smooth on schemes when it is relatively
representable and every representing scheme base change has smooth projection.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.Groupoids.Hom

namespace SmoothOnSchemes

end SmoothOnSchemes

end AlgebraicGeometry.Groupoids.Hom
