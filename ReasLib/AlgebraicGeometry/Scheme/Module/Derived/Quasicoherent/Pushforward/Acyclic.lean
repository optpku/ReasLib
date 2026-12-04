/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Unbounded.Acyclic.Right
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.CohomologicalDimension
import ReasLib.AlgebraicGeometry.Scheme.HigherDirectImage.Affine
import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Acyclic.Characterization

/-!
# Acyclic objects and derived pushforward

This module reexports the acyclic-object approach to unbounded right
derived functors of finite cohomological dimension. It also exposes
cohomological dimension bounds for derived pushforward of complexes with
quasicoherent cohomology, including bounds uniform under base change.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh.pushforward

end AlgebraicGeometry.Scheme.DerivedQCoh.pushforward
