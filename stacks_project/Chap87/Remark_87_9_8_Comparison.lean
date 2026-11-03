/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalScheme.ChosenFppf.Points
public import ReasLib.AlgebraicGeometry.FormalScheme.ChosenFppf.Affine
public import stacks_project.Chap87.Definition_87_9_9_Spf
public import stacks_project.Chap87.Remark_87_9_8_Affine
import StacksCheckRecall

/-!
# Functor of points of an EGA formal scheme on a chosen big fppf site

The fppf functor of points of an EGA formal scheme on `(Sch/S)_fppf` is the
`ULift` of Hom-spaces from the comparison images of objects of the chosen
site.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor Opposite
open AlgebraicGeometry AlgebraicGeometry.ChosenBigFppfSite

namespace AlgebraicGeometry.FormalScheme

/- Remark 87.9.8. The chosen-fppf points presheaf and affine comparison. -/

end AlgebraicGeometry.FormalScheme
