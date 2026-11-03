/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Limit.QcqsAffine.BaseChange.RelativePerfect.Colimit

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

attribute [local instance 2000] CategoryTheory.instHasWeakSheafifyOfHasSheafify

/- Lemma 36.35.9: In Situation 36.35.7 the category of `S`-perfect objects of
`D(𝒪_X)` is the colimit of the categories of `Sᵢ`-perfect objects of `D(𝒪_{Xᵢ})`. -/

