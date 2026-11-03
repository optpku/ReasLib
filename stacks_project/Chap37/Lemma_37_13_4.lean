/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.NaiveCotangent.FinitePresentation
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory ComplexShape HomologicalComplex
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Lemma 37.13.4: if `f : X ⟶ Y` is locally of finite presentation, then near every
point of `X`, the naive cotangent complex is represented by a complex supported in degrees
`-1` and `0`, whose degree `-1` term is quasi-coherent and finite type and whose degree `0`
term is finitely presented. -/

