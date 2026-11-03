/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.GlobalDimension.ResidueField
import StacksCheckRecall

/-!
# Finite Residue-Field Projective Dimension

@stack 00OB
-/

@[expose] public section

universe u

open CategoryTheory IsLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/- Lemma 10.110.4 (Stacks `00OB`): if the residue field of a Noetherian local ring has
projective dimension `n`, then `n` is bounded by the Krull dimension of the ring. -/

