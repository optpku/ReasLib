/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteAlgebraization

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.AlgebraicSpace.SchemeRealization

universe u

/- Lemma 76.43.2: A cartesian adic ladder with finite first stage proper over the
quotient base algebraizes to a finite morphism proper over the complete base. -/

