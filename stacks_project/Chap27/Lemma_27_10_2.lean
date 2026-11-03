/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Algebra.Module.Graded.Shift.NatInt
public import ReasLib.RingTheory.GradedAlgebra.HomogeneousLocalization.Module.Shift
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.MultiplicationPresentation
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.BasicOpen
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Basic

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry TensorProduct

noncomputable section

universe u

/- Lemma 27.10.2: the canonical twist of degree nd is trivial on the basic open defined by a
positive-degree homogeneous element f of degree d. -/

/- The same restricted canonical twist is invertible. -/

/- Canonical twist multiplication in degrees nd and m becomes an isomorphism on the basic
open. -/

/- The action of the degree-nd canonical twist on any twisted module sheaf becomes an
isomorphism on the basic open. -/

/- The canonical comparison from M̃ tensored with the degree-nd twist to the associated sheaf
of the translated grading becomes an isomorphism on the basic open. -/

