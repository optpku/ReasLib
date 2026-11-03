/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.UniqueFactorizationDomain.ACCP
import StacksCheckRecall

/-!
# Irreducible Factorization from ACCP

@stack 034R
-/

@[expose] public section

universe u

variable {R : Type u} [CommRing R] [IsDomain R]

/- Lemma 10.120.3 (Stacks `034R`): the ACCP factorization statement is owned by the reusable
`Ideal.exists_irreducible_factorization_of_accp` bridge. -/

