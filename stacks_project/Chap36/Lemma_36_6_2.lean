/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import stacks_project.Chap36.«36_3_5_1_DerivedQCoh»
import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.ClosedSubset
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory

universe u

/- Lemma 36.6.2 (1): if `X \ T` is retrocompact, the closed-support coreflector sends
`D_QCoh(𝒪_X)` to `D_QCoh,T(𝒪_X)`. -/

/- Lemma 36.6.2 (2): the restricted closed-support coreflector is right adjoint to the
inclusion `D_QCoh,T(𝒪_X) ⥤ D_QCoh(𝒪_X)`. -/

