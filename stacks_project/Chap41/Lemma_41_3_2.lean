/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Unramified.Locus
import StacksCheckRecall

@[expose] public section

universe u v

/- Lemma 41.3.2: for a finite-type algebra over a Noetherian ring, unramifiedness at a
prime `q` lying over `p` is equivalent to formal unramifiedness and essential finite type of
the canonical local homomorphism `Aₚ → B_q`. -/

