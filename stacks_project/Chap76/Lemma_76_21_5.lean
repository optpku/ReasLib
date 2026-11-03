/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.NaiveCotangent.FinitePresentation
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory ComplexShape HomologicalComplex
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Hom
open AlgebraicGeometry.AlgebraicSpace.Hom.NaiveCotangent
open AlgebraicGeometry.AlgebraicSpace.Modules
open scoped AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

/- Lemma 76.21.5: if `f : X ⟶ Y` is locally of finite presentation, then `NL[X/Y]` is
étale locally on `X` quasi-isomorphic to a complex `… → 0 → F⁻¹ → F⁰ → 0 → …` of
quasi-coherent `𝒪_X`-modules with `F⁰` of finite presentation and `F⁻¹` of finite type. -/

