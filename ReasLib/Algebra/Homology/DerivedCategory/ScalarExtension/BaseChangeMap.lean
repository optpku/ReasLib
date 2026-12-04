/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Adjunction

/-!
# Scalar extension and restriction on derived categories

This module re-exports the derived extension and restriction of scalars along a homomorphism
of commutative rings, together with their adjunction. It also exports the cochain-level unit
that exhibits derived restriction of scalars as a right-derived functor.
-/

@[expose] public section

universe u

namespace CategoryTheory.ModuleCat

variable {R S : Type u} [CommRing R] [CommRing S]

end CategoryTheory.ModuleCat
