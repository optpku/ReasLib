/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat


/-!
# Flat surjective morphisms as epimorphisms

This module re-exports Mathlib's theory of flat scheme morphisms, including
the result that every flat surjective morphism is an epimorphism in the
category of schemes. In particular, two morphisms out of its target agree
if their composites with the flat surjective morphism agree.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Flat

end AlgebraicGeometry.Flat
