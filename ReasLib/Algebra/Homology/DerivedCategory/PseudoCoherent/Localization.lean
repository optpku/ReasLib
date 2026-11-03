/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.PseudoCoherent
import ReasLib.Algebra.Module.LocalizedModule.Away.Cover

@[expose] public section

/-!
# Pseudo-coherence on principal-open covers

@stack 066D

Pseudo-coherence of a derived module can be checked after localizing on principal opens whose
denominators generate the unit ideal.  The reusable API is indexed by a set of denominators,
matching Mathlib's `of_localizationSpan` interfaces; the finite-family presentation lives in the
`Localization.FiniteFamily` companion leaf.  The commutative-ring assumption is the canonical
project model for principal-open localization and the symmetric derived tensor used by the Stacks
statement.
-/

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory.DerivedCategory.IsMPseudoCoherent

variable {R : Type u} [CommRing R]

-- Proof strategy: descend homology vanishing and finite presentation from the localizations using
-- `Module.subsingleton_of_localizationSpan` and `Module.FinitePresentation.of_localizationSpan`,
-- then induct on the highest nonzero homology degree by attaching a finite free approximation and
-- applying the triangulated stability of `IsMPseudoCoherent` to its cone.

-- Proof strategy: use `IsMPseudoCoherent.extension` in the forward direction and
-- `of_localizationSpan` in the reverse direction.

end CategoryTheory.DerivedCategory.IsMPseudoCoherent

namespace CategoryTheory.DerivedCategory.IsPseudoCoherent

variable {R : Type u} [CommRing R]

-- Proof strategy: rewrite pseudo-coherence as `m`-pseudo-coherence for every `m`, apply
-- `IsMPseudoCoherent.of_localizationSpan` degreewise, and reassemble the canonical
-- pseudo-coherent model.

-- Proof strategy: use `IsPseudoCoherent.extension` in the forward direction and
-- `of_localizationSpan` in the reverse direction.

end CategoryTheory.DerivedCategory.IsPseudoCoherent
