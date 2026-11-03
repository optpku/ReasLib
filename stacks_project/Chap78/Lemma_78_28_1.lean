/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.ChangeOfSite
public import stacks_project.Chap78.Lemma_78_28_1_InverseImage
import StacksCheckRecall

/-!
# Quotient stacks and change of big site
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.ChosenBigFppfSite

universe u v w

/- Lemma 78.28.1. For an inclusion of two big fppf sites and a groupoid
in algebraic spaces over a base sheaf on the smaller slice, the quotient
of the inverse-image groupoid is canonically equivalent to the inverse image
of the quotient stack. The constructed comparison has direction
`f⁻¹[U/R] ⟶ [f⁻¹U/f⁻¹R]`; its based quasi-inverse gives the displayed
source direction `[f⁻¹U/f⁻¹R] ⟶ f⁻¹[U/R]`. -/

