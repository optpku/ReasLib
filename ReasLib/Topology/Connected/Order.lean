/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Min Cui, Qiming Dai, Shu Miao, Wanli Ma, Yi Yuan, Zichen Wang, Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.Connected.Metric
public import ReasLib.Order.OrdConnected
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Tactic.TFAE

/-!
# Connected subsets of the real line

A nonempty subset of the real line is connected exactly when it contains the
closed interval between any two of its points. The equivalence with order
connectedness is stated both for topological connectedness and for connectedness
in the induced metric.

## References

* Terence Tao, *Analysis II*, Chapter 2, Section 4.
-/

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

/-- A nonempty subset of the real line is connected if and only if it is order-connected. -/
lemma Real.isConnected_iff_ordConnected_of_nonempty
    {X : Set Real} (hX : X.Nonempty) : IsConnected X ↔ Set.OrdConnected X := by
  constructor
  · intro hconn
    exact (isPreconnected_iff_ordConnected (s := X)).1 hconn.2
  · intro hOrd
    constructor
    · exact hX
    · exact (isPreconnected_iff_ordConnected (s := X)).2 hOrd

/-- For a nonempty subset of the real line, connectedness through the induced metric, containment of every closed interval between strictly ordered members, and order-connectedness are equivalent. -/
theorem Metric.isConnectedSubset_real_tfae (X : Set Real) (hX : X.Nonempty) :
    List.TFAE
      [Metric.IsConnectedSubset Real X,
        ∀ ⦃x y : Real⦄, x ∈ X → y ∈ X → x < y → Set.Icc x y ⊆ X,
        Set.OrdConnected X] := by
  simpa only [Metric.isConnectedSubset_iff_isConnected] using Real.isConnected_tfae X hX

end
