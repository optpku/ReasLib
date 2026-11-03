/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Sequence.Koszul.Homology.First

/-!
# Zeroth homology of a finite-family Koszul complex

The zeroth object is owned categorically as the cokernel of the outgoing differential in the
low-degree chain model.  Quotient presentations can be supplied as separate comparison APIs.
@stack 062E
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory.Limits

namespace KoszulComplex.Homology.H0

variable {R : Type u} [CommRing R] {n : ℕ}

end KoszulComplex.Homology.H0
