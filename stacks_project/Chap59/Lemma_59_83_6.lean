/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Curve.DenseOpen
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Sheaf
open AlgebraicGeometry.Scheme.Etale.CurveCohomology

universe u

/- Lemma 59.83.6: for constructible torsion abelian étale sheaves in Situation 59.83.1,
the eight cohomological properties are invariant under restriction to a dense open
subscheme followed by extension by zero. -/

