/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Quasicoherent.Pushforward.SheafyTrace.Finiteness
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.PseudoCoherent.Noetherian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Proper

/-!
# Sheafy trace for proper morphisms of Noetherian algebraic spaces

For a proper morphism of Noetherian algebraic spaces, the canonical sheafy-trace
morphism `Rf_* RHom(L, a(K)) ⟶ RHom(Rf_* L, K)` is an isomorphism when `L` is
bounded above with coherent cohomology and `K` is bounded below.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules
open CategoryTheory CategoryTheory.MonoidalClosed
open DerivedCategory.TStructure

universe u

namespace AlgebraicGeometry.AlgebraicSpace.DerivedQCoh

end AlgebraicGeometry.AlgebraicSpace.DerivedQCoh
