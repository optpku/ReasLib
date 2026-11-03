/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.AdicCompletion.NaiveCotangent.Homotopy
import StacksCheckRecall

/-!
# Lemma 88.3.1

The completed naive cotangent complex of an object of (88.2.0.2) is well
defined in the homotopy category of complexes of modules.
-/

@[expose] public section

open CategoryTheory
open Algebra.NaiveCotangent.Adic

universe u

/- Lemma 88.3.1: Let `A` be a Noetherian ring and let `I ⊂ A` be an ideal.
Let `B` be an object of (88.2.0.2), i.e. an `I`-adically complete `A`-algebra
of topologically finite type. The completed naive cotangent complex
`NL_{B/A}^∧` is well defined in `K(B)`: for any two finite completed
polynomial presentations, the associated two-term complexes
`naiveCotangent I P` and `naiveCotangent I Q` are homotopy equivalent. -/

