/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.KrullDimension
public import Mathlib.Topology.LocallyClosed
public import Mathlib.Topology.Sets.OpenCover
public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Topology.Sets.Closeds
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Catenary Topological Spaces

This module owns catenarity expressed through intervals of irreducible closed subsets and its
basic transport and locality API.
-/

@[expose] public section

universe u v

open Set Order

namespace TopologicalSpace

variable {X : Type u} [TopologicalSpace X]

/-- The relative codimension of comparable irreducible closed subsets. The comparison proof is
used directly to select the initial element of the interval, so no auxiliary `Fact` instance is
needed. -/
noncomputable def codimBetween (T T' : IrreducibleCloseds X) (hTT' : T ≤ T') : ℕ∞ :=
  coheight (⟨T, le_rfl, hTT'⟩ : Set.Icc T T')

/-- A topological space is catenary if every comparable pair of irreducible
closed subsets has finite relative codimension and every maximal chain in that interval has the
prescribed common length. -/
@[stacks 02I1]
class CatenarySpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- Comparable irreducible closed subsets have finite relative codimension. -/
  finite_codimBetween {T T' : IrreducibleCloseds X} (hTT' : T ≤ T') :
    codimBetween T T' hTT' < ⊤
  /-- Every maximal chain in an irreducible-closed interval has the prescribed common length. -/
  maximalIrreducibleClosedChainsHaveLength {T T' : IrreducibleCloseds X}
      (hTT' : T ≤ T') (s : Set (Set.Icc T T')) (hs : IsMaxChain (· ≤ ·) s) :
      s.encard = ENat.toNat (codimBetween T T' hTT') + 1

namespace CatenarySpace

end CatenarySpace

namespace IsOpenCover

end IsOpenCover

end TopologicalSpace
