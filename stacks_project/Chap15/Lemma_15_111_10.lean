/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.FieldTheory.Galois.IntegralClosure.ResidueField

/-!
# Lemma 15.111.10

@stack 0BRK
-/

@[expose] public section

open scoped Pointwise

universe u v w

/-
Lemma 15.111.10 (current Stacks numbering: Lemma 15.112.10, tag `0BRK`).
Let `A` be a normal domain with fraction field `K`, let `L / K` be a possibly
infinite Galois extension, and let `B = integralClosure A L`.

(1) `Gal(L/K)` acts transitively on the primes of `B` above a fixed prime of
    `A`.
(2) For `q` above `p`, the residue-field extension `κ(q) / κ(p)` is normal.
(3) The decomposition group of `q` surjects onto `Aut(κ(q) / κ(p))`.

The checks below use the profinite ReasLib owners.  In particular, clauses (2)
and (3) do not specialize the finite-group API from Lemma 15.111.9.
-/

section

variable {A : Type u} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
variable {K : Type v} [Field K] [Algebra A K] [IsFractionRing A K]
variable {L : Type w} [Field L] [Algebra A L] [Algebra K L]
variable [IsScalarTower A K L] [IsGalois K L]

end
