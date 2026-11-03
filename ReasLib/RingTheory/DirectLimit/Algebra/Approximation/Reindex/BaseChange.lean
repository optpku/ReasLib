/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DirectLimit.Algebra.Approximation.BaseChange.Properties
public import ReasLib.RingTheory.DirectLimit.Algebra.Approximation.Reindex.Core
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Base change under reindexing

This leaf records the stage base-change computation after an order-isomorphic
change of indices.  The data-only reindexing API remains available without the
base-change import.
-/

@[expose] public section

universe u v w x

noncomputable section

namespace Ring.DirectLimit.Algebra.Approximation.Hom

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
variable {f : R →+* S}

end Ring.DirectLimit.Algebra.Approximation.Hom
