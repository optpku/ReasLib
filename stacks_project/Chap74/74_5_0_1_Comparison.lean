/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.HomOfCocontinuous
public import stacks_project.Chap66.Lemma_66_18_6
public import stacks_project.Chap66.Lemma_66_29_2_Pullback
public import stacks_project.Chap66.«66_18_11_1_Restrict»
public import stacks_project.Chap66.«66_27_0_6_Site»

/-!
# Affine étale comparison for algebraic spaces

The special-cocontinuous inclusion of affine objects in the small étale site of an algebraic
space induces a morphism of ringed topoi from `(X_affine,étale, 𝒪_X restricted)` to
`(X_étale, 𝒪_X)`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.AlgebraicSpace
