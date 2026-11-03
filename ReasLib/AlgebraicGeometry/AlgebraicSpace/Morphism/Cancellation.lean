/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation

/-!
# Cancellation of morphism properties along postcomposition

Representability and the representable relative properties of being locally of
finite type, locally quasi-finite, separated, or a monomorphism pass from a
composite morphism of algebraic spaces to its first factor. An immersion
(resp. closed immersion) cancels against a locally separated (resp. separated)
postcomposition.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MorphismProperty

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace IsImmersion

end IsImmersion

namespace IsClosedImmersion

end IsClosedImmersion

end AlgebraicGeometry.AlgebraicSpace
