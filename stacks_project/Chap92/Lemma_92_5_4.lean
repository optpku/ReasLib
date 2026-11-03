/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CotangentComplex.Finiteness
import StacksCheckRecall

/-!
# Finite André-Quillen homology of finite-type algebras

Lemma 92.5.4 records that if `A` is Noetherian and `A → B` is of finite type, then every
cohomology module of the André-Quillen complex `L_{B/A}` is a finite `B`-module.
-/

@[expose] public section

universe u

/- Lemma 92.5.4. Let `A` be a Noetherian ring. Let `A → B` be a finite type ring map.
Then `H^n(L_{B/A})` is a finite `B`-module for all `n : ℤ`. -/

