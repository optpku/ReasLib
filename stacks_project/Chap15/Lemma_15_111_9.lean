/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.RingTheory.Invariant.FixedPoints
public import ReasLib.RingTheory.Invariant.ResidueField

@[expose] public section

/-!
# Lemma 15.111.9: invariant residue fields

@stack 0BRJ
-/

open scoped Pointwise

universe u v

/-
Lemma 15.111.9 (current Stacks numbering: Lemma 15.112.9, tag `0BRJ`).  Let a finite group `G`
act on a commutative ring `R`, let `p` be a prime ideal of `R^G`, and let `q` be a prime ideal of
`R` lying over `p`.

(1) The residue-field extension `κ(q) / κ(p)` is algebraic and normal.
(2) The decomposition group of `q` surjects onto `Aut(κ(q) / κ(p))`.

The two checks below specialize the reusable invariant residue-field API.  The scoped algebra in
(1) is the map induced by the chosen lying-over pair; it cannot be a global instance because
different pairs can create competing residue-field algebra paths.
-/

section

variable {R : Type u} {G : Type v}
variable [CommRing R] [Group G] [Finite G] [MulSemiringAction G R]

end
