/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Quasicoherent.RestrictedPushforward
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Coproduct

/-!
# Restricted derived pushforward and coproducts

This module re-exports the setting for restricting derived pushforward along a
quasi-compact, quasi-separated morphism of algebraic spaces to complexes with
quasi-coherent cohomology. It also re-exports categorical machinery for studying
preservation of coproducts by this functor.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory
open CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace.DerivedQCoh.pushforwardCohomologyIn

end AlgebraicGeometry.AlgebraicSpace.DerivedQCoh.pushforwardCohomologyIn
