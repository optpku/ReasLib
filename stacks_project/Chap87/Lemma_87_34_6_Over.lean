/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.EtaleOver
public import stacks_project.Chap66.Lemma_66_18_3_Site
public import stacks_project.Chap87.Lemma_87_34_3_Reduction

/-! # Étale morphisms of formal algebraic spaces over a base

The formal étale slice and its constructors are owned by the shared library.
The legacy reduction interface remains available to the chapter's consumers.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.MorphismProperty

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace

variable {S : Scheme.{u}}

end AlgebraicGeometry.FormalAlgebraicSpace
