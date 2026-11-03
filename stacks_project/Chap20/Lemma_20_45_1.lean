/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Gluing.TwoOpen

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.RingedSpace.ModuleDerived.Gluing

/-
Lemma 20.45.1: derived modules on two opens `U` and `V` covering a ringed space glue when their
restrictions to `U ⊓ V` are isomorphic.  Moreover, compatible local morphisms from a fixed gluing
to an ambient target extend to a global morphism.

The reusable owner keeps the direct-versus-iterated restriction transport explicit as
`TwoOpen.overlapIso`; its predicates infer the opens and ambient objects from the local object and
morphism types.
-/

end
