/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap67.Definition_67_48_3_IntegralClosure
public import stacks_project.Chap67.Definition_67_48_3_RelativeSpectrum
public import stacks_project.Chap67.Definition_67_48_3_Normalization
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Normalization.Construction
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

/- Definition 67.48.3: for a scheme `S` and a quasi-compact quasi-separated morphism
`f : Y ⟶ X` of algebraic spaces over `S`, the normalization of `X` in `Y` is the morphism
`ν = Hom.fromNormalization f : Hom.normalization f ⟶ X` over `S`, where
`Hom.normalization f` is the relative spectrum of the integral closure of `𝒪_X` in
`f_* 𝒪_Y`. The canonical map from `Y` gives a factorization of `f`. -/

