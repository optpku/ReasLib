/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Pushforward
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Quasicoherent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import Mathlib.CategoryTheory.IsomorphismClasses

/-!
# Derived pushforward of quasi-coherent modules on algebraic spaces

This module re-exports K-injective right-derived pushforward for all modules
and for quasi-coherent modules, together with the derived coherator. It also
re-exports flatness of morphisms of algebraic spaces as tested on étale scheme
squares and the categorical API for isomorphism classes.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry.AlgebraicSpace.QCoh.Derived

end AlgebraicGeometry.AlgebraicSpace.QCoh.Derived
