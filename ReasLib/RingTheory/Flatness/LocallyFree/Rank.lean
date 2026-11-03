/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Flatness.LocallyFree.Finite

/-!
# Rank Criteria for Finite Local Freeness

This leaf owns the rank-at-stalk interface for `Module.FiniteLocallyFree`.
Natural-valued rank is canonical; the integer-valued statements are thin
source-compatible companions for the formulation used in Chapter 10.
-/

@[expose] public section

universe u v

namespace Module

namespace FiniteLocallyFree

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end FiniteLocallyFree

end Module
