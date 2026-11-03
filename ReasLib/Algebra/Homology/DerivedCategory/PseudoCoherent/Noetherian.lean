/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Noetherian homology criteria for pseudo-coherence

@stack 066E

Over a Noetherian ring, the bounded-above finite-homology description is the natural derived
category interface for pseudo-coherence.  The final module statement is kept unbundled so it can
be used without choosing a category presentation.
-/

open CategoryTheory
open DerivedCategory.TStructure

noncomputable section

universe u v

namespace CategoryTheory.DerivedCategory.IsMPseudoCoherent

variable {R : Type u} [Ring R] [IsNoetherianRing R]

-- Proof strategy: compare with a bounded finite-free approximation for the forward implication;
-- conversely apply the bounded-above homology criterion after using Noetherianity to make every
-- finite homology module pseudo-coherent in the required shifted degree.

end CategoryTheory.DerivedCategory.IsMPseudoCoherent

namespace CategoryTheory.DerivedCategory.IsPseudoCoherent

variable {R : Type u} [Ring R] [IsNoetherianRing R]

-- Proof strategy: apply the `m`-pseudo-coherent criterion in every degree and use the canonical
-- all-degree characterization of pseudo-coherence.

end CategoryTheory.DerivedCategory.IsPseudoCoherent

namespace Module

variable {R : Type u} [Ring R] [IsNoetherianRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

-- Proof strategy: a finite module admits a bounded-above finite-free resolution over a
-- Noetherian ring; in the reverse direction, take degree-zero homology of a pseudo-coherent
-- representative and use finiteness of homology of a termwise finite-free complex.

end Module
