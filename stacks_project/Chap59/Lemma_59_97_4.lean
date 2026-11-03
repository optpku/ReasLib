/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Hypercohomology.ClosedPoints
import StacksCheckRecall

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

/- Lemma 59.97.4: an unbounded derived object of abelian étale sheaves on a finite-type
scheme over a separably closed field, with cohomology supported in closed points, is zero
if and only if its hypercohomology vanishes in every integer degree. -/

