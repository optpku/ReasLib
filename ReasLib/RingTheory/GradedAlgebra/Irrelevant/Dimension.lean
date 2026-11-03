/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.GradedAlgebra.Irrelevant
public import ReasLib.RingTheory.KrullDimension.FiniteType.Local
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Dimension at the irrelevant closed point

The global-to-local comparison is separated from Hilbert functions.  Its only
geometric input is that every minimal prime lies below the irrelevant ideal.
-/

open scoped HomogeneousIdeal
open TopologicalSpace

universe u v

namespace HomogeneousIdeal.Irrelevant

variable {k : Type u} {S : Type v} [Field k] [CommRing S] [Algebra k S]
variable (𝒜 : ℕ → Submodule k S) [GradedAlgebra 𝒜]

variable [Algebra.FiniteType (𝒜 0) S]

end HomogeneousIdeal.Irrelevant
