/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CotangentComplex.Transitivity
import StacksCheckRecall

/-!
# Vanishing of the relative cotangent complex on top

If `L_{C/B}` vanishes in `D(C)`, the first transitivity map
`tensorMap : tensor A B C ⟶ derived A C` is an isomorphism.
-/

@[expose] public section

universe u

/- Lemma 92.8.5: let `A → B → C` be ring maps such that `L_{C/B} = 0`. Then
`L_{C/A} = L_{B/A} ⊗^L_B C` in `D(C)`, as invertibility of the first
canonical transitivity map. -/

