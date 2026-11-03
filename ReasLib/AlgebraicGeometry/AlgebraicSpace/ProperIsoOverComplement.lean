/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ProperIsoOverOpen
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.ClosedImmersion.Complement

/-!
# Proper morphisms of algebraic spaces that are isomorphisms over a closed complement

A morphism `f : X' ⟶ X` is proper and an isomorphism over the complementary
open of a closed immersion `i : Z ⟶ X` when it is proper and an isomorphism
over `closedImmersionComplementι i`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.AlgebraicSpace
