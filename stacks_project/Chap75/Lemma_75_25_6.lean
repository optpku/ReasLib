/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Quasicoherent.Associated.Limit
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory CategoryTheory.Limits

universe u

/- Lemma 75.25.6: for a proper, flat morphism of finite presentation to `Spec R` and a
sequential inverse system of `R`-modules with epimorphic transitions, the canonical map
from the associated module of the inverse limit to the inverse limit of the associated
modules induces an isomorphism after applying `DQ_X` to the target. Equivalently, as in
the source proof, postcomposition is bijective on morphisms from every object of
`DerivedQCoh X`. -/

