/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Embedding
import StacksCheckRecall

/-!
Lemma 15.66.6 (0G8Y): a pseudo-coherent derived module admits, in every degree, a morphism to a
single finitely presented module which is injective on that degree of homology.  The reusable
owner also exports the differential-cokernel map used by later projective- and Tor-amplitude
arguments.

@stack 0G8Y
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

/- Lemma 15.66.6 (0G8Y), in its canonical pseudo-coherent-object namespace. -/

#check @CategoryTheory.to_single_of_differential_cokernel

