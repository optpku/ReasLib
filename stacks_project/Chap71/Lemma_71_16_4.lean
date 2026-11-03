/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ProjectiveBundle.Conormal
import StacksCheckRecall

/-! # Lemma 71.16.4 -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.InvertibleQuotient
open AlgebraicGeometry.AlgebraicSpace.ProjectiveBundle
open AlgebraicGeometry.AlgebraicSpace.ProjectiveBundle.SymmetricPresentation
open AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 71.16.4: sections, invertible quotient classes, conormal comparison, and base change. -/

