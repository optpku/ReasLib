/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DirectLimit.Algebra.Approximation
public import ReasLib.RingTheory.DirectLimit.Reindex.Core
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Core data for reindexed algebra approximations

This leaf owns pulling a directed approximation and its finite-type data back
along an explicit order isomorphism.  Colimit, base-change, and optional
property transport are independent companion layers.
-/

@[expose] public section

universe u v x

noncomputable section

namespace Ring.DirectLimit.Algebra.Approximation

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

namespace Hom

variable {f : R →+* S}

end Hom

namespace FiniteType

variable {f : R →+* S}

end FiniteType

end Ring.DirectLimit.Algebra.Approximation
