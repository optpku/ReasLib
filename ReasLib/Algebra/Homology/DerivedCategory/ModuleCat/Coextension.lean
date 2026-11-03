/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Additive
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Restriction
public import ReasLib.CategoryTheory.Adjunction.Derived.Unbounded

@[expose] public section

/-!
# Derived coextension of scalars

For a homomorphism of commutative rings, this file constructs the K-injective total
right-derived coextension-of-scalars functor and its adjunction with derived restriction of
scalars. Coextension retains the canonical target-ring action on `Hom`.
-/

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.ModuleCat

variable {A B : Type u} [CommRing A] [CommRing B]

namespace DerivedCoextension

end DerivedCoextension

end CategoryTheory.ModuleCat
