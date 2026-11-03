/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.CyclesOnFibers
public import stacks_project.Chap62.Lemma_62_6_6_Relative

/-!
# Support of relative cycles

This file records the support of a family of fibrewise `r`-cycles, as the
union of the images of the fibrewise geometric supports in the total space.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.RelativeCycle

/- The support is the union of the images of the fibrewise geometric supports. -/

/- Support membership is witnessed by a point in a fibrewise geometric support. -/

/- Support membership can be tested in the fibre through the given point. -/

end AlgebraicGeometry.RelativeCycle
