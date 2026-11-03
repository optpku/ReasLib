/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Moving
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry BigOperators

noncomputable section

universe u

/- Lemma 43.24.1: a closed subvariety of a nonsingular projective variety is a
multiplicity-one component of a proper intersection whose residual components
have improved incidence with a prescribed finite family. -/

