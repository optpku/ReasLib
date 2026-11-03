/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.ProperStalk
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme
open CategoryTheory.Sheaf

universe u

/- Lemma 59.91.13. For a proper morphism, the geometric stalks of higher direct images
of a torsion abelian étale sheaf are canonically its geometric-fibre cohomology groups;
for a bounded-below derived object with torsion cohomology, the same holds degreewise. -/

