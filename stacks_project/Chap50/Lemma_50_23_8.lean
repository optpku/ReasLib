/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Gysin.Cohomology.Differential

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Hom

universe u

/- Lemma 50.23.8: for a smooth morphism `f : X ⟶ S` and a finitely presented
Koszul-regular closed immersion `i : Z ⟶ X` whose conormal sheaf has rank `c`, the
cohomological Gysin maps `γ^(p,q)` commute with the relative de Rham differentials. -/

