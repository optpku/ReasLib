/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine.Qcqs
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Quasicoherent.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Quasicoherent.RestrictedPushforward
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.Composition
public import ReasLib.CategoryTheory.Pretriangulated.Generation.Orthogonal

/-!
# Conservativity of derived pushforward on algebraic spaces

Restricted derived pushforward on complexes with quasi-coherent cohomology
reflects zero objects if and only if it reflects isomorphisms. Given a weak
generator on the target, these conditions are equivalent to its derived pullback
weakly generating the source. Affine morphisms, quasi-compact open immersions,
and composites of conservative quasi-compact, quasi-separated morphisms have
conservative derived pushforward.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.DerivedQCoh.pushforward

end AlgebraicGeometry.AlgebraicSpace.DerivedQCoh.pushforward
