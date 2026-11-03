/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Flat.Availability
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Pseudo-coherence under derived extension of scalars

@stack 0650
@stack 0H76

This file states scalar-extension results using an explicit ring homomorphism.  The API is owned
by the pseudo-coherence predicates, so it is independent of `Algebra` instances and tensor
notation chosen by a downstream application. The existing derived-availability witness is
explicit at its first use; in a module universe containing the base ring, the canonical
cell-model producer supplies it.
-/

open CategoryTheory

noncomputable section

universe uR uS v

namespace CategoryTheory.DerivedCategory.IsMPseudoCoherent

variable {R : Type uR} {S : Type uS} [CommRing R] [CommRing S]

-- Proof strategy: extend a bounded-above finite-free approximation of `K` termwise along `σ`,
-- identify the resulting complex with derived extension, and transport the required homology
-- isomorphisms and degree-`m` epimorphism through the exact derived functor.

end CategoryTheory.DerivedCategory.IsMPseudoCoherent

namespace CategoryTheory.DerivedCategory.IsPseudoCoherent

variable {R : Type uR} {S : Type uS} [CommRing R] [CommRing S]

-- Proof strategy: apply the `m`-pseudo-coherent extension theorem in every degree and use the
-- canonical all-degree characterization of pseudo-coherence.

-- Proof strategy: the reverse implication is `extension`; for reflection, use nilpotent
-- devissage along the surjection and lift finite free approximations through successive
-- square-zero quotients of `RingHom.ker σ`.

end CategoryTheory.DerivedCategory.IsPseudoCoherent
