/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections.UnderlyingComparison
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward.Underlying

@[expose] public section

open AlgebraicGeometry
open AlgebraicGeometry.RingedSpace
open AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward.Underlying
open AlgebraicGeometry.RingedSpace.Module.Derived.Sections.UnderlyingComparison

/-
Lemma 20.32.7 (0D5Y): for a derived module `K`, derived sections on an open set agree with
derived sections of the underlying abelian sheaf; for a morphism of ringed spaces, derived
pushforward commutes with passage to underlying abelian sheaves.  The reusable owners expose both
the functor-level isomorphisms and their objectwise components.
-/

end
