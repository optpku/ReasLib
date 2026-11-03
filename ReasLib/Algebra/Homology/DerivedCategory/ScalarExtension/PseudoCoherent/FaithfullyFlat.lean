/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.PseudoCoherent
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Faithfully flat descent of pseudo-coherence

@stack 068R

This file states faithfully flat descent directly for an explicit ring homomorphism and the
canonical derived extension-of-scalars functor.  No ambient `Algebra` instance or chosen complex
model appears in the public interface.  The commutative-ring assumption is the canonical module
category model for the derived tensor in the source statement.
-/

open CategoryTheory

noncomputable section

universe uR uS v

namespace CategoryTheory.DerivedCategory.IsMPseudoCoherent

variable {R : Type uR} {S : Type uS} [CommRing R] [CommRing S]

-- Proof strategy: descend homology vanishing and finite presentation along `hf`, then induct on
-- the top nonzero homology degree using a finite free approximation and its distinguished cone.

-- Proof strategy: combine `of_faithfullyFlat` with `IsMPseudoCoherent.extension`.

end CategoryTheory.DerivedCategory.IsMPseudoCoherent

namespace CategoryTheory.DerivedCategory.IsPseudoCoherent

variable {R : Type uR} {S : Type uS} [CommRing R] [CommRing S]

-- Proof strategy: apply the faithfully flat `m`-pseudo-coherent descent theorem in every degree
-- and use the all-degree characterization of pseudo-coherence.

-- Proof strategy: combine `of_faithfullyFlat` with `IsPseudoCoherent.extension`.

end CategoryTheory.DerivedCategory.IsPseudoCoherent
