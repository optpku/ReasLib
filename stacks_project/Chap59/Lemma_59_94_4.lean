/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Specialization.SmoothProper
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

/- Lemma 59.94.4: for a smooth proper morphism and a locally constant abelian étale
sheaf with prime-to-characteristic torsion geometric stalks, specialization on the
geometric stalks of the derived direct image is an isomorphism. -/

