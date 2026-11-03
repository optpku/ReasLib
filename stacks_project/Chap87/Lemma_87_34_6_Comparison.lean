/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.EtaleSite.Comparison
public import stacks_project.Chap87.Lemma_87_34_6_Over

/-! # Class-based compatibility for the étale comparison

These specializations retain the legacy reduction interface used by the affine comparison.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace

variable {S : Scheme.{u}} {X : (Over S)ᵒᵖ ⥤ Type u}

end AlgebraicGeometry.FormalAlgebraicSpace
