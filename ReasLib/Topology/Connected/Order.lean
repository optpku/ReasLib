/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import ReasLib.Order.OrdConnected
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Tactic.TFAE

@[expose] public section

/-- For a nonempty subset of the real line, connectedness, containment of every closed interval
between strictly ordered points, and order-connectedness are equivalent. -/
theorem Real.isConnected_tfae (X : Set Real) (hX : X.Nonempty) :
    List.TFAE
      [IsConnected X,
        ∀ ⦃x y : Real⦄, x ∈ X → y ∈ X → x < y → Set.Icc x y ⊆ X,
        Set.OrdConnected X] := by
  tfae_have 1 ↔ 3 := by
    constructor
    · intro hconn
      exact (isPreconnected_iff_ordConnected (s := X)).1 hconn.2
    · intro hOrd
      exact ⟨hX, (isPreconnected_iff_ordConnected (s := X)).2 hOrd⟩
  tfae_have 2 ↔ 3 := Set.forall_Icc_subset_of_lt_iff_ordConnected X
  tfae_finish

end
