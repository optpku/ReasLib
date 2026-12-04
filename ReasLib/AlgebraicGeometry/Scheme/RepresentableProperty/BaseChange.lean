/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.RepresentableProperty
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.MorphismProperty.Local

/-!
# Representable morphism properties and base change

This module re-exports the construction that lifts a morphism property of schemes
to a property of representable morphisms of presheaves on schemes over a base.
The lifted property is tested on the scheme morphisms obtained by pulling back
along sections of the target. The imports also provide the fpqc topology and
locality machinery for morphism properties.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MorphismProperty

universe u

namespace AlgebraicGeometry.Scheme.representableMorphismProperty

end AlgebraicGeometry.Scheme.representableMorphismProperty
