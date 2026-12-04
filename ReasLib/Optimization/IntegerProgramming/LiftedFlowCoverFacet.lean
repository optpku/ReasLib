/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

module

public import ReasLib.Optimization.IntegerProgramming.FlowCoverFacet
public import ReasLib.Optimization.IntegerProgramming.FlowCoverLiftCoefficients
import ReasLib.Analysis.Convex.SupportingHyperplane
import ReasLib.LinearAlgebra.Dual.Kernel
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Facets from lifted flow-cover inequalities

For an ordered single-node flow cover with a cut at its excess,
validity of a lifted inequality reduces to comparing each outside
coordinate's affine cost with the lifting profile on the feasible
flow interval. When outside capacities are positive, two distinct
contacts per outside coordinate characterize when the valid inequality
defines a facet. If the outside capacities are also bounded by the
budget, this criterion is equivalent to admissibility of each pair
of lifting coefficients.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014), Section 7.3.
-/

public section

open scoped BigOperators

namespace OrderedFlowCover

variable {n : ℕ}

/-- For an enumerated cover, a valid cut at `λ` bounds `λ` strictly below the maximum cover
capacity. -/
private theorem cutIndex_lt_coverSup
    (a : Fin n → ℝ)
    (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n)
    {lam : ℝ} {r : ℕ}
    (hcoverOrder : enumerates C coverOrder)
    (hr : isCutIndex a C coverOrder lam r) :
    lam < C.sup' (cutIndex_nonempty a C coverOrder hr) a := by
  -- Convert the explicit witness from `exists_gt_of_cutIndex` into the `sup'` formulation.
  exact
    (Finset.lt_sup'_iff (cutIndex_nonempty a C coverOrder hr)).2
      (exists_gt_of_cutIndex a C coverOrder hcoverOrder hr)

/-- For nonnegative capacities, an enumerated flow cover with a valid cut at its excess defines a
zero-lifted facet. -/
theorem zeroLiftFacet_of_cutIndex
    (a : Fin n → ℝ)
    (b : ℝ)
    (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n)
    (r : ℕ)
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hC : IsFlowCover a b C)
    (hcoverOrder : enumerates C coverOrder)
    (hr : isCutIndex a C coverOrder (flow_cover_excess a b C) r) :
    flow_cover_inequality_facet_defining a b C := by
  -- Record the canonical excess data needed for the zero-lifted facet.
  have hCnonempty : C.Nonempty := cutIndex_nonempty a C coverOrder hr
  have hlam_pos : 0 < flow_cover_excess a b C := flow_cover_excess_pos a b C hC
  have hcover_sum : C.sum a = b + flow_cover_excess a b C := by
    -- Rearrange the definition of the excess into the source sum equation.
    rw [flow_cover_excess_eq_sum_sub]
    linarith
  have hlam_max :
      flow_cover_excess a b C < C.sup' hCnonempty a := by
    -- The cut index directly supplies the strict-cover-maximum witness.
    exact cutIndex_lt_coverSup a C coverOrder hcoverOrder hr
  exact
    flow_cover_zero_lifting_facet_defining_of_lt_max
      b
      a
      C
      (flow_cover_excess a b C)
      ha_nonneg
      hCnonempty
      hcover_sum
      hlam_pos
      hlam_max

/-- When the outside lifting coefficients vanish, the lifted inequality defines a facet
exactly when the base inequality defines a facet. -/
theorem liftedFacet_zero_iff
    (a : Fin n → ℝ)
    (b : ℝ)
    (C : Finset (Fin n)) :
    flow_cover_lifted_inequality_facet_defining a b C (fun _ ↦ 0) (fun _ ↦ 0) b ↔
      flow_cover_inequality_facet_defining a b C := by
  constructor
  · intro hfacet
    -- Unfold both owners and rewrite the lifted pieces to the zero-lifted ones.
    rw [flow_cover_lifted_inequality_facet_defining_iff] at hfacet
    rw [flow_cover_inequality_facet_defining_iff]
    constructor
    · intro p hp
      have hpValid := hfacet.1 hp
      simpa [flow_cover_lifted_value_zero] using hpValid
    · simpa [liftedFace_zero] using hfacet.2
  · intro hfacet
    -- The converse direction is the same normalization in reverse.
    rw [flow_cover_lifted_inequality_facet_defining_iff]
    rw [flow_cover_inequality_facet_defining_iff] at hfacet
    constructor
    · intro p hp
      have hpValid := hfacet.1 hp
      simpa [flow_cover_lifted_value_zero] using hpValid
    · simpa [liftedFace_zero] using hfacet.2

/-- A contact of one outside affine cost with the lifting profile extends to a point of the lifted
equality face, supported outside the cover only at that coordinate. -/
theorem exists_facePoint_of_contact
    (a α β : Fin n → ℝ)
    (b : ℝ)
    (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n)
    (r : ℕ)
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hC : IsFlowCover a b C)
    (hcoverOrder : enumerates C coverOrder)
    (hordered : Antitone fun h : Fin C.card ↦ a (coverOrder h))
    (hr : isCutIndex a C coverOrder (flow_cover_excess a b C) r)
    (i : Fin n)
    (hiC : i ∉ C)
    {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) (min (a i) b))
    (hcontact :
      α i * z + β i =
        flow_cover_lifting_function
          b (flow_cover_excess a b C) (a ∘ coverOrder) z) :
    ∃ p : (Fin n → ℝ) × (Fin n → ℝ),
      p ∈ flow_cover_lifted_face a b C α β b ∧
        p.1 i = 1 ∧
          p.2 i = z ∧
            ∀ j, j ∉ C → j ≠ i → p.1 j = 0 ∧ p.2 j = 0 := by
  classical
  have hoptimizer :=
    complement_mem_objectiveValues
      a b C coverOrder r ha_nonneg hC hcoverOrder hordered hr
      ⟨hz.1, hz.2.trans (min_le_right _ _)⟩
  rcases exists_extension_of_objective
      a b C coverOrder hcoverOrder (cutIndex_nonempty a C coverOrder hr)
      i hiC hz hoptimizer with
    ⟨p, hp, hpx, hpy, hpCover, hpOutside⟩
  have hiOutside : i ∈ Finset.univ \ C := by
    simp [hiC]
  have houtside :
      (Finset.univ \ C).sum (fun j ↦ α j * p.2 j + β j * p.1 j) =
        α i * z + β i := by
    rw [Finset.sum_eq_single_of_mem i hiOutside]
    · rw [hpx, hpy]
      ring
    · intro j hj hji
      have hjC : j ∉ C := (Finset.mem_sdiff.mp hj).2
      rcases hpOutside j hjC hji with ⟨hxj, hyj⟩
      rw [hxj, hyj]
      ring
  refine ⟨p, ?_, hpx, hpy, hpOutside⟩
  rw [mem_flow_cover_lifted_face_iff, flow_cover_lifted_value_eq, houtside,
    hpCover, hcontact]
  exact ⟨subset_convexHull ℝ (single_node_flow_set a b) hp, sub_add_cancel _ _⟩

/-- Global validity of a lifted flow-cover inequality implies each outside affine cost is valid on
its effective interval. -/
private theorem cappedValid_of_liftedValid
    (a α β : Fin n → ℝ)
    (b : ℝ)
    (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n)
    (r : ℕ)
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hC : IsFlowCover a b C)
    (hcoverOrder : enumerates C coverOrder)
    (hordered : Antitone fun h : Fin C.card ↦ a (coverOrder h))
    (hr : isCutIndex a C coverOrder (flow_cover_excess a b C) r)
    (hglobal :
      ∀ ⦃p : (Fin n → ℝ) × (Fin n → ℝ)⦄,
        p ∈ convexHull ℝ (single_node_flow_set a b) →
          flow_cover_lifted_value a b C α β p ≤ b)
    (i : Fin n)
    (hiC : i ∉ C) :
    ∀ y ∈ Set.Icc (0 : ℝ) (min (a i) b),
      α i * y + β i ≤
        flow_cover_lifting_function
          b (flow_cover_excess a b C) (a ∘ coverOrder) y := by
  intro y hy
  have hoptimizer :=
    complement_mem_objectiveValues
      a b C coverOrder r ha_nonneg hC hcoverOrder hordered hr
      ⟨hy.1, hy.2.trans (min_le_right _ _)⟩
  rcases exists_extension_of_objective
      a b C coverOrder hcoverOrder (cutIndex_nonempty a C coverOrder hr) i hiC hy hoptimizer with
    ⟨p, hp, hpx, hpy, hpCover, hpOutside⟩
  have hpValid := hglobal (subset_convexHull ℝ (single_node_flow_set a b) hp)
  have hiOutside : i ∈ Finset.univ \ C := by simp [hiC]
  have houtside :
      (Finset.univ \ C).sum (fun j ↦ α j * p.2 j + β j * p.1 j) =
        α i * y + β i := by
    rw [Finset.sum_eq_single_of_mem i hiOutside]
    · rw [hpx, hpy]
      ring
    · intro j hj hji
      have hjC : j ∉ C := (Finset.mem_sdiff.mp hj).2
      rcases hpOutside j hjC hji with ⟨hxj, hyj⟩
      rw [hxj, hyj]
      ring
  -- Substitute the attained cover objective and isolate the chosen outside affine cost.
  rw [flow_cover_lifted_value_eq, houtside, hpCover] at hpValid
  linarith

/-- Pointwise capped validity on all outside coordinates implies validity of the lifted flow-cover
inequality on the whole convex hull. -/
private theorem liftedValid_of_all_cappedValid
    (a α β : Fin n → ℝ)
    (b : ℝ)
    (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n)
    (r : ℕ)
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hC : IsFlowCover a b C)
    (hcoverOrder : enumerates C coverOrder)
    (hordered : Antitone fun h : Fin C.card ↦ a (coverOrder h))
    (hr : isCutIndex a C coverOrder (flow_cover_excess a b C) r)
    (hvalid :
      ∀ i, i ∉ C →
        ∀ y ∈ Set.Icc (0 : ℝ) (min (a i) b),
          α i * y + β i ≤
            flow_cover_lifting_function
              b (flow_cover_excess a b C) (a ∘ coverOrder) y) :
    ∀ ⦃p : (Fin n → ℝ) × (Fin n → ℝ)⦄,
      p ∈ convexHull ℝ (single_node_flow_set a b) →
        flow_cover_lifted_value a b C α β p ≤ b := by
  let f := flow_cover_lifting_function b (flow_cover_excess a b C) (a ∘ coverOrder)
  have hf_zero : f 0 = 0 := by
    exact liftingFunction_zero
      a b C coverOrder r ha_nonneg hC hcoverOrder hordered hr
  have hsuper : SequenceIndependentLifting.is_superadditive_on_Icc f b := by
    exact liftingFunction_superadditive a b C coverOrder ha_nonneg hC hcoverOrder
  have hsource :
      single_node_flow_set a b ⊆ {p | flow_cover_lifted_value a b C α β p ≤ b} := by
    intro p hp
    rcases (mem_single_node_flow_set_iff a b p).mp hp with
      ⟨hx_binary, hy_nonneg, hy_sum, hy_capacity⟩
    let J : Finset (Fin n) := Finset.univ \ C
    let z : ℝ := J.sum p.2
    have hcover_nonneg : 0 ≤ C.sum p.2 :=
      Finset.sum_nonneg fun j hj ↦ hy_nonneg j
    have hsum_split : J.sum p.2 + C.sum p.2 = ∑ j : Fin n, p.2 j := by
      dsimp [J]
      exact Finset.sum_sdiff (Finset.subset_univ C) (f := p.2)
    have hz : z ∈ Set.Icc (0 : ℝ) b := by
      constructor
      · exact Finset.sum_nonneg fun j hj ↦ hy_nonneg j
      · dsimp [z]
        linarith
    have hcover_mem :
        flow_cover_value a b C p ∈
          flow_cover_lifting_objective_values
            b (flow_cover_excess a b C) (a ∘ coverOrder) z := by
      simpa [z, J] using
        coverValue_mem_objectiveValues
          a b C coverOrder hcoverOrder hp
    have hcover_sup :
        flow_cover_value a b C p ≤
          sSup
            (flow_cover_lifting_objective_values
              b (flow_cover_excess a b C) (a ∘ coverOrder) z) :=
      le_csSup
        (flow_cover_lifting_objective_values_bddAbove
          b (flow_cover_excess a b C) (a ∘ coverOrder) z)
        hcover_mem
    have hcover_bound : flow_cover_value a b C p ≤ b - f z := by
      dsimp [f]
      rw [flow_cover_lifting_function]
      linarith
    have hterm :
        ∀ i ∈ J,
          α i * p.2 i + β i * p.1 i ≤ f (p.2 i) := by
      intro i hi
      have hiC : i ∉ C := (Finset.mem_sdiff.mp hi).2
      rcases hx_binary i with hxi | hxi
      · have hy_zero : p.2 i = 0 := by
          have hy_upper := hy_capacity i
          rw [hxi] at hy_upper
          simpa using le_antisymm (by simpa using hy_upper) (hy_nonneg i)
        simp [hxi, hy_zero, hf_zero]
      · have hy_le_b : p.2 i ≤ b := by
          have hrest_nonneg : 0 ≤ ∑ j ∈ Finset.univ.erase i, p.2 j :=
            Finset.sum_nonneg fun j hj ↦ hy_nonneg j
          have hsplit :
              (∑ j : Fin n, p.2 j) = p.2 i + ∑ j ∈ Finset.univ.erase i, p.2 j := by
            rw [add_comm]
            exact
              (Finset.sum_erase_add (s := Finset.univ) (f := p.2) (Finset.mem_univ i)).symm
          rw [hsplit] at hy_sum
          linarith
        have hy_le_a : p.2 i ≤ a i := by
          simpa [hxi] using hy_capacity i
        have hy_interval : p.2 i ∈ Set.Icc (0 : ℝ) (min (a i) b) :=
          ⟨hy_nonneg i, le_min hy_le_a hy_le_b⟩
        simpa [hxi, f] using hvalid i hiC (p.2 i) hy_interval
    have houtside_bound :
        J.sum (fun i ↦ α i * p.2 i + β i * p.1 i) ≤ f z := by
      calc
        J.sum (fun i ↦ α i * p.2 i + β i * p.1 i) ≤
            J.sum (fun i ↦ f (p.2 i)) := Finset.sum_le_sum hterm
        _ ≤ f z := by
          by_cases hJ : J.Nonempty
          · exact
              SequenceIndependentLifting.superadditive_sum_le_of_nonempty
                p.2 f b hsuper J hJ
                (fun j hj ↦ ⟨hy_nonneg j, (Finset.single_le_sum
                  (fun k hk ↦ hy_nonneg k) hj).trans hz.2⟩)
                hz
          · have hJempty : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJ
            simp [hJempty, z, hf_zero]
    -- The cover contribution and all local contributions fit below the common profile budget.
    change flow_cover_lifted_value a b C α β p ≤ b
    rw [flow_cover_lifted_value_eq]
    dsimp [J] at houtside_bound
    linarith
  intro p hp
  -- Convexity extends validity from the original mixed-binary set to its convex hull.
  exact
    convexHull_min hsource (convex_liftedValue_sublevel a α β b b C) hp

/-- At a tight original single-node-flow point, every selected outside coordinate is a contact of
its affine lifting cost with the common profile. -/
theorem contact_of_tight
    (a α β : Fin n → ℝ)
    (b : ℝ)
    (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n)
    (r : ℕ)
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hC : IsFlowCover a b C)
    (hcoverOrder : enumerates C coverOrder)
    (hordered : Antitone fun h : Fin C.card ↦ a (coverOrder h))
    (hr : isCutIndex a C coverOrder (flow_cover_excess a b C) r)
    (hvalid :
      ∀ i, i ∉ C →
        ∀ y ∈ Set.Icc (0 : ℝ) (min (a i) b),
          α i * y + β i ≤
            flow_cover_lifting_function
              b (flow_cover_excess a b C) (a ∘ coverOrder) y)
    {p : (Fin n → ℝ) × (Fin n → ℝ)}
    (hp : p ∈ single_node_flow_set a b)
    (hpTight : flow_cover_lifted_value a b C α β p = b)
    (i : Fin n) (hiC : i ∉ C) (hxi : p.1 i = 1) :
    α i * p.2 i + β i =
      flow_cover_lifting_function
        b (flow_cover_excess a b C) (a ∘ coverOrder) (p.2 i) := by
  classical
  let f := flow_cover_lifting_function b (flow_cover_excess a b C) (a ∘ coverOrder)
  let J : Finset (Fin n) := Finset.univ \ C
  let z : ℝ := J.sum p.2
  rcases (mem_single_node_flow_set_iff a b p).mp hp with
    ⟨hx_binary, hy_nonneg, hy_sum, hy_capacity⟩
  have hcover_nonneg : 0 ≤ C.sum p.2 :=
    Finset.sum_nonneg fun j hj ↦ hy_nonneg j
  have hsum_split : J.sum p.2 + C.sum p.2 = ∑ j : Fin n, p.2 j := by
    dsimp [J]
    exact Finset.sum_sdiff (Finset.subset_univ C) (f := p.2)
  have hz : z ∈ Set.Icc (0 : ℝ) b := by
    constructor
    · exact Finset.sum_nonneg fun j hj ↦ hy_nonneg j
    · dsimp [z]
      linarith
  have hcover_mem :
      flow_cover_value a b C p ∈
        flow_cover_lifting_objective_values
          b (flow_cover_excess a b C) (a ∘ coverOrder) z := by
    simpa [z, J] using
      coverValue_mem_objectiveValues
        a b C coverOrder hcoverOrder hp
  have hcover_sup :
      flow_cover_value a b C p ≤
        sSup
          (flow_cover_lifting_objective_values
            b (flow_cover_excess a b C) (a ∘ coverOrder) z) :=
    le_csSup
      (flow_cover_lifting_objective_values_bddAbove
        b (flow_cover_excess a b C) (a ∘ coverOrder) z)
      hcover_mem
  have hcover_bound : flow_cover_value a b C p ≤ b - f z := by
    dsimp [f]
    rw [flow_cover_lifting_function]
    linarith
  have hf_zero : f 0 = 0 := by
    exact liftingFunction_zero
      a b C coverOrder r ha_nonneg hC hcoverOrder hordered hr
  have hterm :
      ∀ j ∈ J, α j * p.2 j + β j * p.1 j ≤ f (p.2 j) := by
    intro j hj
    have hjC : j ∉ C := (Finset.mem_sdiff.mp hj).2
    rcases hx_binary j with hxj | hxj
    · have hyj : p.2 j = 0 := by
        have hupper := hy_capacity j
        rw [hxj] at hupper
        exact le_antisymm (by simpa using hupper) (hy_nonneg j)
      simp [hxj, hyj, hf_zero]
    · have hy_le_b : p.2 j ≤ b := by
        have hrest_nonneg : 0 ≤ ∑ k ∈ Finset.univ.erase j, p.2 k :=
          Finset.sum_nonneg fun k hk ↦ hy_nonneg k
        have hsplit :
            (∑ k : Fin n, p.2 k) = p.2 j + ∑ k ∈ Finset.univ.erase j, p.2 k := by
          rw [add_comm]
          exact
            (Finset.sum_erase_add (s := Finset.univ) (f := p.2) (Finset.mem_univ j)).symm
        rw [hsplit] at hy_sum
        linarith
      have hy_le_a : p.2 j ≤ a j := by
        simpa [hxj] using hy_capacity j
      have hy_interval : p.2 j ∈ Set.Icc (0 : ℝ) (min (a j) b) :=
        ⟨hy_nonneg j, le_min hy_le_a hy_le_b⟩
      simpa [hxj, f] using hvalid j hjC (p.2 j) hy_interval
  have hsuper : SequenceIndependentLifting.is_superadditive_on_Icc f b := by
    exact liftingFunction_superadditive a b C coverOrder ha_nonneg hC hcoverOrder
  have hprofileSum : J.sum (fun j ↦ f (p.2 j)) ≤ f z := by
    by_cases hJ : J.Nonempty
    · exact
        SequenceIndependentLifting.superadditive_sum_le_of_nonempty
          p.2 f b hsuper J hJ
          (fun j hj ↦ ⟨hy_nonneg j, (Finset.single_le_sum
            (fun k hk ↦ hy_nonneg k) hj).trans hz.2⟩)
          hz
    · have hJempty : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJ
      simp [hJempty, z, hf_zero]
  apply le_antisymm
  · simpa [hxi, f] using hterm i (by simp [J, hiC])
  · by_contra hnot
    have hiStrict : f (p.2 i) > α i * p.2 i + β i := lt_of_not_ge hnot
    have houtsideStrict :
        J.sum (fun j ↦ α j * p.2 j + β j * p.1 j) <
          J.sum (fun j ↦ f (p.2 j)) := by
      refine Finset.sum_lt_sum hterm ?_
      exact ⟨i, by simp [J, hiC], by simpa [hxi] using hiStrict⟩
    have htotalStrict : flow_cover_lifted_value a b C α β p < b := by
      rw [flow_cover_lifted_value_eq]
      dsimp [J] at houtsideStrict
      linarith
    linarith

/-- The flow at a selected coordinate of a feasible single-node point lies in its effective capped
interval. -/
theorem selectedFlow_mem_cappedInterval
    (a : Fin n → ℝ) (b : ℝ)
    {p : (Fin n → ℝ) × (Fin n → ℝ)}
    (hp : p ∈ single_node_flow_set a b)
    (i : Fin n) (hxi : p.1 i = 1) :
    p.2 i ∈ Set.Icc (0 : ℝ) (min (a i) b) := by
  rcases (mem_single_node_flow_set_iff a b p).mp hp with
    ⟨-, hy_nonneg, hy_sum, hy_capacity⟩
  have hy_le_a : p.2 i ≤ a i := by
    simpa [hxi] using hy_capacity i
  have hrest_nonneg : 0 ≤ ∑ j ∈ Finset.univ.erase i, p.2 j :=
    Finset.sum_nonneg fun j hj ↦ hy_nonneg j
  have hsplit :
      (∑ j : Fin n, p.2 j) = p.2 i + ∑ j ∈ Finset.univ.erase i, p.2 j := by
    rw [add_comm]
    exact
      (Finset.sum_erase_add (s := Finset.univ) (f := p.2) (Finset.mem_univ i)).symm
  have hy_le_b : p.2 i ≤ b := by
    rw [hsplit] at hy_sum
    linarith
  exact ⟨hy_nonneg i, le_min hy_le_a hy_le_b⟩

/-- Global lifted validity is equivalent to validity of every outside affine cost on its effective
interval. -/
theorem liftedValid_iff_all_cappedValid
    (a α β : Fin n → ℝ)
    (b : ℝ)
    (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n)
    (r : ℕ)
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hC : IsFlowCover a b C)
    (hcoverOrder : enumerates C coverOrder)
    (hordered : Antitone fun h : Fin C.card ↦ a (coverOrder h))
    (hr : isCutIndex a C coverOrder (flow_cover_excess a b C) r) :
    (∀ ⦃p : (Fin n → ℝ) × (Fin n → ℝ)⦄,
        p ∈ convexHull ℝ (single_node_flow_set a b) →
          flow_cover_lifted_value a b C α β p ≤ b) ↔
      ∀ i, i ∉ C →
        ∀ y ∈ Set.Icc (0 : ℝ) (min (a i) b),
          α i * y + β i ≤
            flow_cover_lifting_function
              b (flow_cover_excess a b C) (a ∘ coverOrder) y := by
  constructor
  · intro hglobal i hiC
    -- Optimizer-backed extension points test the global inequality one coordinate at a time.
    exact cappedValid_of_liftedValid
      a α β b C coverOrder r ha_nonneg hC hcoverOrder hordered hr hglobal i hiC
  · intro hlocal
    -- Superadditivity combines all locally valid outside contributions.
    exact liftedValid_of_all_cappedValid
      a α β b C coverOrder r ha_nonneg hC hcoverOrder hordered hr hlocal

/-- The cover projection maps ambient single-node-flow directions back into the ambient direction. -/
theorem pairProjection_mem_ambientDirection
    (a : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n))
    {v : (Fin n → ℝ) × (Fin n → ℝ)}
    (hv : v ∈ (affineSpan ℝ (convexHull ℝ (single_node_flow_set a b))).direction) :
    pairProjection C v ∈
      (affineSpan ℝ (convexHull ℝ (single_node_flow_set a b))).direction := by
  let R := pairProjection (n := n) C
  let P : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    convexHull ℝ (single_node_flow_set a b)
  have himage : R '' P ⊆ P := by
    rintro q ⟨p, hp, rfl⟩
    exact pairProjection_mem_convexHull a b C hp
  have hmapAffineLe : (affineSpan ℝ P).map R.toAffineMap ≤ affineSpan ℝ P := by
    rw [AffineSubspace.map_span]
    exact affineSpan_mono ℝ himage
  have hmapDirectionLe : Submodule.map R (affineSpan ℝ P).direction ≤
      (affineSpan ℝ P).direction := by
    have hdirection := AffineSubspace.direction_le hmapAffineLe
    simpa only [AffineSubspace.map_direction, LinearMap.toAffineMap_linear] using hdirection
  exact hmapDirectionLe (Submodule.mem_map.mpr ⟨v, hv, rfl⟩)

/-- At a positive-capacity coordinate outside the cover, every pair of selector and flow
coordinate values occurs in an ambient single-node-flow direction. -/
theorem outsidePair_mem_ambientDirection
    (a : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n))
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hC : IsFlowCover a b C)
    (h_excess_lt_some : ∃ j ∈ C, flow_cover_excess a b C < a j)
    {i : Fin n} (hiC : i ∉ C) (hi_pos : 0 < a i)
    (sx sy : ℝ) :
    ((fun j ↦ if j = i then sx else 0),
        fun j ↦ if j = i then sy else 0) ∈
      (affineSpan ℝ (convexHull ℝ (single_node_flow_set a b))).direction := by
  rcases h_excess_lt_some with ⟨j₀, hj₀C, hj₀lt⟩
  have hbaseDirection :=
    flowCoverOutsideSupportedPair_mem_faceDirection
      a b C ha_nonneg hC hj₀C hj₀lt hiC sx sy
      (fun hai ↦ by linarith)
  exact AffineSubspace.direction_le
    (affineSpan_mono ℝ (fun p hp ↦ (mem_flow_cover_face_iff a b C p).mp hp |>.1))
    hbaseDirection

/-- Every cover-supported direction of the zero-lifted face is a direction of the lifted face. -/
private theorem supported_mem_liftedDirection
    (a α β : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n))
    {v : (Fin n → ℝ) × (Fin n → ℝ)}
    (hv : v ∈ (affineSpan ℝ (flow_cover_face a b C)).direction)
    (hsupport : pairProjection C v = v) :
    v ∈ (affineSpan ℝ (flow_cover_lifted_face a b C α β b)).direction := by
  let R := pairProjection (n := n) C
  let F₀ : Set ((Fin n → ℝ) × (Fin n → ℝ)) := flow_cover_face a b C
  let F : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    flow_cover_lifted_face a b C α β b
  have himage : R '' F₀ ⊆ F := by
    rintro q ⟨p, hp, rfl⟩
    exact pairProjection_mem_liftedFace a α β b C hp
  have hmapAffineLe : (affineSpan ℝ F₀).map R.toAffineMap ≤ affineSpan ℝ F := by
    rw [AffineSubspace.map_span]
    exact affineSpan_mono ℝ himage
  have hmapDirectionLe :
      Submodule.map R (affineSpan ℝ F₀).direction ≤ (affineSpan ℝ F).direction := by
    -- Pass to directions after mapping the affine span, then use the named map formula.
    have hdirection := AffineSubspace.direction_le hmapAffineLe
    simpa only [AffineSubspace.map_direction, LinearMap.toAffineMap_linear] using hdirection
  have hvMap : v ∈ Submodule.map R (affineSpan ℝ F₀).direction := by
    exact Submodule.mem_map.mpr ⟨v, hv, hsupport⟩
  exact hmapDirectionLe hvMap

/-- The direction of a nonempty lifted equality face lies in the ambient direction and in the
kernel of its canonical support map. -/
theorem liftedDirection_le_inf_ker
    (a α β : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n))
    (hfaceNonempty : (flow_cover_lifted_face a b C α β b).Nonempty) :
    (affineSpan ℝ (flow_cover_lifted_face a b C α β b)).direction ≤
      (affineSpan ℝ (convexHull ℝ (single_node_flow_set a b))).direction ⊓
        LinearMap.ker (liftedSupportMap a α β b C) := by
  classical
  let P : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    convexHull ℝ (single_node_flow_set a b)
  let F : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    flow_cover_lifted_face a b C α β b
  let L : ((Fin n → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] ℝ :=
    liftedSupportMap a α β b C
  let δ : ℝ := b - ∑ j ∈ C, flowCoverSupportCoeff a b C j
  rcases hfaceNonempty with ⟨q, hqF⟩
  have hlevel : ∀ x ∈ F, L x = δ := by
    intro x hx
    have hxValue := (mem_flow_cover_lifted_face_iff a b C α β b x).mp hx |>.2
    have hsplit := liftedValue_eq_support_add_const a α β b C x
    dsimp [L, δ]
    linarith
  have hspanLevel :
      (affineSpan ℝ F : Set ((Fin n → ℝ) × (Fin n → ℝ))) ⊆ {x | L x = δ} := by
    intro x hx
    -- Constancy of a linear functional is an affine condition, so it extends to the span.
    refine affineSpan_induction (k := ℝ) (s := F)
      (p := fun y : (Fin n → ℝ) × (Fin n → ℝ) ↦ L y = δ) hx ?_ ?_
    · intro y hy
      exact hlevel y hy
    · intro t x y z hx hy hz
      simp [hx, hy, hz, sub_eq_add_neg, add_comm]
  intro v hv
  refine ⟨?_, ?_⟩
  · -- Forgetting equality preserves membership in the ambient affine direction.
    exact AffineSubspace.direction_le
      (affineSpan_mono ℝ (fun x hx ↦
        (mem_flow_cover_lifted_face_iff a b C α β b x).mp hx |>.1)) hv
  · have hqSpan : q ∈ affineSpan ℝ F := subset_affineSpan ℝ F hqF
    change L v = 0
    rw [AffineSubspace.mem_direction_iff_eq_vsub_right hqSpan] at hv
    rcases hv with ⟨x, hxSpan, rfl⟩
    have hxLevel : L x = δ := hspanLevel hxSpan
    have hqLevel : L q = δ := hlevel q hqF
    simp [vsub_eq_sub, hxLevel, hqLevel]

/-- Two distinct contacts in every outside coordinate span all outside directions; after removing
them, the cover projection transports the residual zero-lifted direction into the lifted face. -/
theorem liftedDirection_eq_inf_ker_of_contacts
    (a α β : Fin n → ℝ)
    (b : ℝ)
    (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n)
    (r : ℕ)
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hC : IsFlowCover a b C)
    (hcoverOrder : enumerates C coverOrder)
    (hordered : Antitone fun h : Fin C.card ↦ a (coverOrder h))
    (hr : isCutIndex a C coverOrder (flow_cover_excess a b C) r)
    (hcontacts :
      ∀ i, i ∉ C →
        ∃ y' ∈ Set.Icc (0 : ℝ) (min (a i) b),
          ∃ y'' ∈ Set.Icc (0 : ℝ) (min (a i) b),
            y' ≠ y'' ∧
              α i * y' + β i =
                flow_cover_lifting_function
                  b (flow_cover_excess a b C) (a ∘ coverOrder) y' ∧
              α i * y'' + β i =
                flow_cover_lifting_function
                  b (flow_cover_excess a b C) (a ∘ coverOrder) y'') :
    (affineSpan ℝ (flow_cover_lifted_face a b C α β b)).direction =
      (affineSpan ℝ (convexHull ℝ (single_node_flow_set a b))).direction ⊓
        LinearMap.ker (liftedSupportMap a α β b C) := by
  classical
  let P : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    convexHull ℝ (single_node_flow_set a b)
  let F₀ : Set ((Fin n → ℝ) × (Fin n → ℝ)) := flow_cover_face a b C
  let F : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    flow_cover_lifted_face a b C α β b
  let D : Submodule ℝ ((Fin n → ℝ) × (Fin n → ℝ)) := (affineSpan ℝ P).direction
  let FD : Submodule ℝ ((Fin n → ℝ) × (Fin n → ℝ)) := (affineSpan ℝ F).direction
  let L : ((Fin n → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] ℝ :=
    liftedSupportMap a α β b C
  have hzeroFacet :=
    zeroLiftFacet_of_cutIndex
      a b C coverOrder r ha_nonneg hC hcoverOrder hr
  rcases (isFacetOf_iff.mp hzeroFacet.2).1 with ⟨q₀, hq₀F⟩
  let q := pairProjection C q₀
  have hqF : q ∈ F := by
    exact pairProjection_mem_liftedFace a α β b C hq₀F
  have hqOutside (j : Fin n) (hjC : j ∉ C) : q.1 j = 0 ∧ q.2 j = 0 := by
    simp [q, pairProjection, coordinateProjection, hjC]
  have hcontactData :
      ∀ k : {i : Fin n // i ∉ C},
        ∃ y' ∈ Set.Icc (0 : ℝ) (min (a k.1) b),
          ∃ y'' ∈ Set.Icc (0 : ℝ) (min (a k.1) b),
            y' ≠ y'' ∧
              α k.1 * y' + β k.1 =
                flow_cover_lifting_function
                  b (flow_cover_excess a b C) (a ∘ coverOrder) y' ∧
              α k.1 * y'' + β k.1 =
                flow_cover_lifting_function
                  b (flow_cover_excess a b C) (a ∘ coverOrder) y'' := by
    intro k
    exact hcontacts k.1 k.2
  choose y₁ hy₁ y₂ hy₂ hyNe hy₁Contact hy₂Contact using hcontactData
  have hp₁Exists :
      ∀ k : {i : Fin n // i ∉ C},
        ∃ p : (Fin n → ℝ) × (Fin n → ℝ),
          p ∈ F ∧ p.1 k.1 = 1 ∧ p.2 k.1 = y₁ k ∧
            ∀ j, j ∉ C → j ≠ k.1 → p.1 j = 0 ∧ p.2 j = 0 := by
    intro k
    exact exists_facePoint_of_contact
      a α β b C coverOrder r ha_nonneg hC hcoverOrder hordered hr
      k.1 k.2 (hy₁ k) (hy₁Contact k)
  have hp₂Exists :
      ∀ k : {i : Fin n // i ∉ C},
        ∃ p : (Fin n → ℝ) × (Fin n → ℝ),
          p ∈ F ∧ p.1 k.1 = 1 ∧ p.2 k.1 = y₂ k ∧
            ∀ j, j ∉ C → j ≠ k.1 → p.1 j = 0 ∧ p.2 j = 0 := by
    intro k
    exact exists_facePoint_of_contact
      a α β b C coverOrder r ha_nonneg hC hcoverOrder hordered hr
      k.1 k.2 (hy₂ k) (hy₂Contact k)
  choose p₁ hp₁F hp₁x hp₁y hp₁Outside using hp₁Exists
  choose p₂ hp₂F hp₂x hp₂y hp₂Outside using hp₂Exists
  let dX : {i : Fin n // i ∉ C} → (Fin n → ℝ) × (Fin n → ℝ) := fun k ↦ p₁ k - q
  let dY : {i : Fin n // i ∉ C} → (Fin n → ℝ) × (Fin n → ℝ) := fun k ↦ p₂ k - p₁ k
  have hdXMem (k : {i : Fin n // i ∉ C}) : dX k ∈ FD := by
    exact AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ F (hp₁F k)) (subset_affineSpan ℝ F hqF)
  have hdYMem (k : {i : Fin n // i ∉ C}) : dY k ∈ FD := by
    exact AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ F (hp₂F k)) (subset_affineSpan ℝ F (hp₁F k))
  have hdXFstSelf (k : {i : Fin n // i ∉ C}) : (dX k).1 k.1 = 1 := by
    simp [dX, hp₁x k, (hqOutside k.1 k.2).1]
  have hdXSndSelf (k : {i : Fin n // i ∉ C}) : (dX k).2 k.1 = y₁ k := by
    simp [dX, hp₁y k, (hqOutside k.1 k.2).2]
  have hdXFstOther (k : {i : Fin n // i ∉ C}) (j : Fin n)
      (hjC : j ∉ C) (hjk : j ≠ k.1) : (dX k).1 j = 0 := by
    rcases hp₁Outside k j hjC hjk with ⟨hpj, -⟩
    simp [dX, hpj, (hqOutside j hjC).1]
  have hdXSndOther (k : {i : Fin n // i ∉ C}) (j : Fin n)
      (hjC : j ∉ C) (hjk : j ≠ k.1) : (dX k).2 j = 0 := by
    rcases hp₁Outside k j hjC hjk with ⟨-, hpj⟩
    simp [dX, hpj, (hqOutside j hjC).2]
  have hdYFstSelf (k : {i : Fin n // i ∉ C}) : (dY k).1 k.1 = 0 := by
    simp [dY, hp₁x k, hp₂x k]
  have hdYSndSelf (k : {i : Fin n // i ∉ C}) : (dY k).2 k.1 = y₂ k - y₁ k := by
    simp [dY, hp₁y k, hp₂y k]
  have hdYFstOther (k : {i : Fin n // i ∉ C}) (j : Fin n)
      (hjC : j ∉ C) (hjk : j ≠ k.1) : (dY k).1 j = 0 := by
    rcases hp₁Outside k j hjC hjk with ⟨hp₁j, -⟩
    rcases hp₂Outside k j hjC hjk with ⟨hp₂j, -⟩
    simp [dY, hp₁j, hp₂j]
  have hdYSndOther (k : {i : Fin n // i ∉ C}) (j : Fin n)
      (hjC : j ∉ C) (hjk : j ≠ k.1) : (dY k).2 j = 0 := by
    rcases hp₁Outside k j hjC hjk with ⟨-, hp₁j⟩
    rcases hp₂Outside k j hjC hjk with ⟨-, hp₂j⟩
    simp [dY, hp₁j, hp₂j]
  apply le_antisymm
  · simpa only [FD, D, L, F, P] using
      liftedDirection_le_inf_ker
        a α β b C ⟨q, hqF⟩
  · intro v hv
    let outsideTerm : {i : Fin n // i ∉ C} → (Fin n → ℝ) × (Fin n → ℝ) := fun k ↦
      v.1 k.1 • dX k +
        ((v.2 k.1 - v.1 k.1 * y₁ k) / (y₂ k - y₁ k)) • dY k
    let w : (Fin n → ℝ) × (Fin n → ℝ) := ∑ k, outsideTerm k
    have houtsideTermMem (k : {i : Fin n // i ∉ C}) : outsideTerm k ∈ FD := by
      exact FD.add_mem
        (FD.smul_mem (v.1 k.1) (hdXMem k))
        (FD.smul_mem ((v.2 k.1 - v.1 k.1 * y₁ k) / (y₂ k - y₁ k)) (hdYMem k))
    have hwMem : w ∈ FD := by
      exact Submodule.sum_mem FD (fun k hk ↦ houtsideTermMem k)
    have houtsideTermFstSelf (k : {i : Fin n // i ∉ C}) :
        (outsideTerm k).1 k.1 = v.1 k.1 := by
      simp [outsideTerm, hdXFstSelf k, hdYFstSelf k]
    have houtsideTermSndSelf (k : {i : Fin n // i ∉ C}) :
        (outsideTerm k).2 k.1 = v.2 k.1 := by
      have hden : y₂ k - y₁ k ≠ 0 := sub_ne_zero.mpr (Ne.symm (hyNe k))
      simp only [outsideTerm, Prod.snd_add, Pi.add_apply, Prod.smul_snd, Pi.smul_apply,
        smul_eq_mul,
        hdXSndSelf k, hdYSndSelf k]
      rw [div_mul_cancel₀ _ hden]
      ring
    have houtsideTermFstOther (k : {i : Fin n // i ∉ C}) (j : Fin n)
        (hjC : j ∉ C) (hjk : j ≠ k.1) : (outsideTerm k).1 j = 0 := by
      simp [outsideTerm, hdXFstOther k j hjC hjk, hdYFstOther k j hjC hjk]
    have houtsideTermSndOther (k : {i : Fin n // i ∉ C}) (j : Fin n)
        (hjC : j ∉ C) (hjk : j ≠ k.1) : (outsideTerm k).2 j = 0 := by
      simp [outsideTerm, hdXSndOther k j hjC hjk, hdYSndOther k j hjC hjk]
    have hwFst (j : Fin n) (hjC : j ∉ C) : w.1 j = v.1 j := by
      let k₀ : {i : Fin n // i ∉ C} := ⟨j, hjC⟩
      dsimp only [w]
      rw [Prod.fst_sum, Finset.sum_apply, Fintype.sum_eq_single k₀]
      · exact houtsideTermFstSelf k₀
      · intro k hkk₀
        apply houtsideTermFstOther k j hjC
        intro hjk
        apply hkk₀
        apply Subtype.ext
        exact hjk.symm
    have hwSnd (j : Fin n) (hjC : j ∉ C) : w.2 j = v.2 j := by
      let k₀ : {i : Fin n // i ∉ C} := ⟨j, hjC⟩
      dsimp only [w]
      rw [Prod.snd_sum, Finset.sum_apply, Fintype.sum_eq_single k₀]
      · exact houtsideTermSndSelf k₀
      · intro k hkk₀
        apply houtsideTermSndOther k j hjC
        intro hjk
        apply hkk₀
        apply Subtype.ext
        exact hjk.symm
    let u := v - w
    have huOutside (j : Fin n) (hjC : j ∉ C) : u.1 j = 0 ∧ u.2 j = 0 := by
      constructor
      · simp [u, hwFst j hjC]
      · simp [u, hwSnd j hjC]
    have hfaceLe : FD ≤ D ⊓ LinearMap.ker L := by
      simpa only [FD, D, L, F, P] using
        liftedDirection_le_inf_ker
          a α β b C ⟨q, hqF⟩
    have huCut : u ∈ D ⊓ LinearMap.ker L := by
      exact sub_mem hv (hfaceLe hwMem)
    have hsupportMapsAgree :
        liftedSupportMap a α β b C u =
          flowCoverSupportLinearMap a b C u := by
      rw [liftedSupportMap_apply]
      have houtsideSum :
          ∑ i ∈ Finset.univ \ C, (α i * u.2 i + β i * u.1 i) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hiC : i ∉ C := (Finset.mem_sdiff.mp hi).2
        rw [(huOutside i hiC).1, (huOutside i hiC).2]
        ring
      rw [houtsideSum, add_zero]
    have huBaseCut :
        u ∈ D ⊓ LinearMap.ker (flowCoverSupportLinearMap a b C) := by
      refine ⟨huCut.1, ?_⟩
      change flowCoverSupportLinearMap a b C u = 0
      rw [← hsupportMapsAgree]
      exact huCut.2
    have huBaseDirection : u ∈ (affineSpan ℝ F₀).direction := by
      rw [flowCoverFaceDirection_eq_polyDirection_inf_supportKer
        a b C ha_nonneg hC (exists_gt_of_cutIndex a C coverOrder hcoverOrder hr)]
      exact huBaseCut
    have huSupported : pairProjection C u = u := by
      apply Prod.ext
      · funext j
        by_cases hjC : j ∈ C
        · simp [pairProjection, coordinateProjection, hjC]
        · simp [pairProjection, coordinateProjection, hjC,
            (huOutside j hjC).1]
      · funext j
        by_cases hjC : j ∈ C
        · simp [pairProjection, coordinateProjection, hjC]
        · simp [pairProjection, coordinateProjection, hjC,
            (huOutside j hjC).2]
    have huMem : u ∈ FD := by
      exact supported_mem_liftedDirection
        a α β b C huBaseDirection huSupported
    simpa [u, add_comm] using FD.add_mem hwMem huMem

/-- The lifted support map has a normalized ambient direction supported entirely on the cover. -/
theorem exists_support_eval_one
    (a α β : Fin n → ℝ)
    (b : ℝ)
    (C : Finset (Fin n))
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hC : IsFlowCover a b C)
    (h_excess_lt_some : ∃ j ∈ C, flow_cover_excess a b C < a j) :
    ∃ w ∈ (affineSpan ℝ (convexHull ℝ (single_node_flow_set a b))).direction,
      (∀ i, i ∉ C → w.1 i = 0 ∧ w.2 i = 0) ∧
        liftedSupportMap a α β b C w = 1 := by
  classical
  let D : Submodule ℝ ((Fin n → ℝ) × (Fin n → ℝ)) :=
    (affineSpan ℝ (convexHull ℝ (single_node_flow_set a b))).direction
  let L₀ : ((Fin n → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] ℝ := flowCoverSupportLinearMap a b C
  have hbaseCodim :
      Module.finrank ℝ ↥(D ⊓ LinearMap.ker L₀) + 1 = Module.finrank ℝ ↥D := by
    simpa only [D, L₀] using
      flowCoverSupportKerCodimOne a b C ha_nonneg hC h_excess_lt_some
  have hbaseNonzero : ∃ v ∈ D, L₀ v ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hcutEq : D ⊓ LinearMap.ker L₀ = D := by
      apply le_antisymm inf_le_left
      intro v hv
      exact ⟨hv, hnone v hv⟩
    rw [hcutEq] at hbaseCodim
    omega
  rcases hbaseNonzero with ⟨v, hvD, hvNonzero⟩
  let q := pairProjection C v
  have hqD : q ∈ D := by
    exact pairProjection_mem_ambientDirection a b C hvD
  have hqOutside (i : Fin n) (hiC : i ∉ C) : q.1 i = 0 ∧ q.2 i = 0 := by
    simp [q, pairProjection, coordinateProjection, hiC]
  have hL₀Projection : L₀ q = L₀ v := by
    dsimp [L₀, flowCoverSupportLinearMap]
    apply congrArg₂ (· - ·)
    · apply Finset.sum_congr rfl
      intro i hiC
      simp [q, pairProjection, coordinateProjection, hiC]
    · apply Finset.sum_congr rfl
      intro i hiC
      simp [q, pairProjection, coordinateProjection, hiC]
  have hLiftedProjection : liftedSupportMap a α β b C q = L₀ q := by
    rw [liftedSupportMap_apply]
    have houtside : ∑ i ∈ Finset.univ \ C, (α i * q.2 i + β i * q.1 i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hiC : i ∉ C := (Finset.mem_sdiff.mp hi).2
      rw [(hqOutside i hiC).1, (hqOutside i hiC).2]
      ring
    rw [houtside, add_zero]
  let w := (L₀ q)⁻¹ • q
  have hwD : w ∈ D := D.smul_mem (L₀ q)⁻¹ hqD
  have hwOutside (i : Fin n) (hiC : i ∉ C) : w.1 i = 0 ∧ w.2 i = 0 := by
    rcases hqOutside i hiC with ⟨hqx, hqy⟩
    simp [w, hqx, hqy]
  have hqNonzero : L₀ q ≠ 0 := by
    rwa [hL₀Projection]
  refine ⟨w, hwD, hwOutside, ?_⟩
  calc
    liftedSupportMap a α β b C w =
        (L₀ q)⁻¹ * liftedSupportMap a α β b C q := by simp [w]
    _ = (L₀ q)⁻¹ * L₀ q := by rw [hLiftedProjection]
    _ = 1 := by field_simp [hqNonzero]

/-- The canonical lifted support map cuts the ambient single-node-flow direction by one dimension. -/
theorem liftedSupportKer_codim_one
    (a α β : Fin n → ℝ)
    (b : ℝ)
    (C : Finset (Fin n))
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hC : IsFlowCover a b C)
    (h_excess_lt_some : ∃ j ∈ C, flow_cover_excess a b C < a j) :
    let L : ((Fin n → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] ℝ :=
      liftedSupportMap a α β b C
    let D : Submodule ℝ ((Fin n → ℝ) × (Fin n → ℝ)) :=
      (affineSpan ℝ (convexHull ℝ (single_node_flow_set a b))).direction
    Module.finrank ℝ ↥(D ⊓ LinearMap.ker L) + 1 = Module.finrank ℝ ↥D := by
  dsimp
  rcases exists_support_eval_one
      a α β b C ha_nonneg hC h_excess_lt_some with ⟨w, hwD, -, hwEval⟩
  exact submodule_finrank_inf_ker_add_one_of_eval_one _ _ hwD hwEval

/-- A valid lifted flow-cover inequality cuts out the exposed face defined by its canonical linear
support map. -/
theorem liftedFace_isExposed
    (a α β : Fin n → ℝ)
    (b : ℝ)
    (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n)
    (r : ℕ)
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hC : IsFlowCover a b C)
    (hcoverOrder : enumerates C coverOrder)
    (hr : isCutIndex a C coverOrder (flow_cover_excess a b C) r)
    (hglobal :
      ∀ ⦃p : (Fin n → ℝ) × (Fin n → ℝ)⦄,
        p ∈ convexHull ℝ (single_node_flow_set a b) →
          flow_cover_lifted_value a b C α β p ≤ b) :
    IsExposed ℝ
      (convexHull ℝ (single_node_flow_set a b))
      (flow_cover_lifted_face a b C α β b) := by
  classical
  let P : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    convexHull ℝ (single_node_flow_set a b)
  let F : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    flow_cover_lifted_face a b C α β b
  let L : ((Fin n → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] ℝ :=
    liftedSupportMap a α β b C
  let δ : ℝ := b - ∑ j ∈ C, flowCoverSupportCoeff a b C j
  have hvalidLinear : ∀ p ∈ P, L p ≤ δ := by
    intro p hp
    have hpValid := hglobal hp
    have hsplit := liftedValue_eq_support_add_const a α β b C p
    dsimp [L, δ]
    linarith
  have hzeroFacet :=
    zeroLiftFacet_of_cutIndex
      a b C coverOrder r ha_nonneg hC hcoverOrder hr
  rcases (isFacetOf_iff.mp hzeroFacet.2).1 with ⟨q₀, hq₀F⟩
  let q := pairProjection C q₀
  have hqF : q ∈ F := pairProjection_mem_liftedFace a α β b C hq₀F
  have hqP : q ∈ P :=
    (mem_flow_cover_lifted_face_iff a b C α β b q).mp hqF |>.1
  have hqEq : L q = δ := by
    have hqValue := (mem_flow_cover_lifted_face_iff a b C α β b q).mp hqF |>.2
    have hsplit := liftedValue_eq_support_add_const a α β b C q
    dsimp [L, δ]
    linarith
  have hfaceEq : F = {p | p ∈ P ∧ L p = δ} := by
    ext p
    rw [mem_flow_cover_lifted_face_iff]
    have hsplit := liftedValue_eq_support_add_const a α β b C p
    dsimp [F, P, L, δ] at *
    constructor
    · rintro ⟨hp, hpEq⟩
      exact ⟨hp, by linarith⟩
    · rintro ⟨hp, hpEq⟩
      exact ⟨hp, by linarith⟩
  have hexposed : IsExposed ℝ P F := by
    rw [hfaceEq, LinearMap.eq_set_eq_toExposed_of_mem (fun ⦃p⦄ hp ↦ hvalidLinear p hp) hqP hqEq]
    exact ContinuousLinearMap.toExposed.isExposed
  simpa only [P, F] using hexposed

/-- Under validity, the lifted equality face is the convex hull of the original single-node-flow
points that are tight. -/
theorem liftedFace_eq_convexHull_tight
    (a α β : Fin n → ℝ)
    (b : ℝ)
    (C : Finset (Fin n))
    (hglobal :
      ∀ ⦃p : (Fin n → ℝ) × (Fin n → ℝ)⦄,
        p ∈ convexHull ℝ (single_node_flow_set a b) →
          flow_cover_lifted_value a b C α β p ≤ b) :
    flow_cover_lifted_face a b C α β b =
      convexHull ℝ
        {p | p ∈ single_node_flow_set a b ∧
          flow_cover_lifted_value a b C α β p = b} := by
  classical
  let A : Set ((Fin n → ℝ) × (Fin n → ℝ)) := single_node_flow_set a b
  let L : ((Fin n → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] ℝ :=
    liftedSupportMap a α β b C
  let δ : ℝ := b - ∑ j ∈ C, flowCoverSupportCoeff a b C j
  have hsource : A ⊆ L ⁻¹' Set.Iic δ := by
    intro p hp
    have hpValid := hglobal (subset_convexHull ℝ A hp)
    have hsplit := liftedValue_eq_support_add_const a α β b C p
    change L p ≤ δ
    calc
      L p = flow_cover_lifted_value a b C α β p -
          ∑ j ∈ C, flowCoverSupportCoeff a b C j := by linarith
      _ ≤ b - ∑ j ∈ C, flowCoverSupportCoeff a b C j :=
        sub_le_sub_right hpValid _
      _ = δ := by rfl
  have hboundary := convexHull_inter_hyperplane_eq A L δ hsource
  calc
    flow_cover_lifted_face a b C α β b =
        convexHull ℝ A ∩ L ⁻¹' {δ} := by
          ext p
          rw [mem_flow_cover_lifted_face_iff]
          have hsplit := liftedValue_eq_support_add_const a α β b C p
          dsimp [A, L, δ] at *
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
          constructor
          · rintro ⟨hp, hpEq⟩
            exact ⟨hp, by linarith⟩
          · rintro ⟨hp, hpEq⟩
            exact ⟨hp, by linarith⟩
    _ = convexHull ℝ (A ∩ L ⁻¹' {δ}) := hboundary
    _ = convexHull ℝ
        {p | p ∈ single_node_flow_set a b ∧
          flow_cover_lifted_value a b C α β p = b} := by
          congr 1
          ext p
          have hsplit := liftedValue_eq_support_add_const a α β b C p
          dsimp [A, L, δ] at *
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
          constructor
          · rintro ⟨hp, hpEq⟩
            exact ⟨hp, by linarith⟩
          · rintro ⟨hp, hpEq⟩
            exact ⟨hp, by linarith⟩

/-- Any homogeneous linear equation satisfied by all tight original points also holds on every
lifted-face direction. -/
theorem liftedDirection_le_ker_of_tight
    (a α β : Fin n → ℝ)
    (b : ℝ)
    (C : Finset (Fin n))
    (K : ((Fin n → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] ℝ)
    (hglobal :
      ∀ ⦃p : (Fin n → ℝ) × (Fin n → ℝ)⦄,
        p ∈ convexHull ℝ (single_node_flow_set a b) →
          flow_cover_lifted_value a b C α β p ≤ b)
    (hsource :
      ∀ p ∈ single_node_flow_set a b,
        flow_cover_lifted_value a b C α β p = b → K p = 0) :
    (affineSpan ℝ (flow_cover_lifted_face a b C α β b)).direction ≤
      LinearMap.ker K := by
  let S : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    {p | p ∈ single_node_flow_set a b ∧ flow_cover_lifted_value a b C α β p = b}
  have hspanLe :
      affineSpan ℝ (flow_cover_lifted_face a b C α β b) ≤
        (LinearMap.ker K).toAffineSubspace := by
    rw [liftedFace_eq_convexHull_tight a α β b C hglobal,
      affineSpan_convexHull]
    rw [affineSpan_le]
    intro p hp
    exact hsource p hp.1 hp.2
  have hdirection := AffineSubspace.direction_le hspanLe
  simpa only [Submodule.toAffineSubspace_direction] using hdirection

/-- Once all outside affine costs are valid, the lifted equality face is a facet exactly when each
cost has two distinct contacts with the common lifting profile. -/
theorem isFacet_iff_all_cappedContacts
    (a α β : Fin n → ℝ)
    (b : ℝ)
    (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n)
    (r : ℕ)
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (ha_outside_pos : ∀ i, i ∉ C → 0 < a i)
    (hC : IsFlowCover a b C)
    (hcoverOrder : enumerates C coverOrder)
    (hordered : Antitone fun h : Fin C.card ↦ a (coverOrder h))
    (hr : isCutIndex a C coverOrder (flow_cover_excess a b C) r)
    (hvalid :
      ∀ i, i ∉ C →
        ∀ y ∈ Set.Icc (0 : ℝ) (min (a i) b),
          α i * y + β i ≤
            flow_cover_lifting_function
              b (flow_cover_excess a b C) (a ∘ coverOrder) y) :
    IsFacetOf
        (convexHull ℝ (single_node_flow_set a b))
        (flow_cover_lifted_face a b C α β b) ↔
      ∀ i, i ∉ C →
        ∃ y' ∈ Set.Icc (0 : ℝ) (min (a i) b),
          ∃ y'' ∈ Set.Icc (0 : ℝ) (min (a i) b),
            y' ≠ y'' ∧
              α i * y' + β i =
                flow_cover_lifting_function
                  b (flow_cover_excess a b C) (a ∘ coverOrder) y' ∧
              α i * y'' + β i =
                flow_cover_lifting_function
                  b (flow_cover_excess a b C) (a ∘ coverOrder) y'' := by
  have hglobal :=
    liftedValid_of_all_cappedValid
      a α β b C coverOrder r ha_nonneg hC hcoverOrder hordered hr hvalid
  constructor
  · intro hfacet
    let D : Submodule ℝ ((Fin n → ℝ) × (Fin n → ℝ)) :=
      (affineSpan ℝ (convexHull ℝ (single_node_flow_set a b))).direction
    let FD : Submodule ℝ ((Fin n → ℝ) × (Fin n → ℝ)) :=
      (affineSpan ℝ (flow_cover_lifted_face a b C α β b)).direction
    let L : ((Fin n → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] ℝ :=
      liftedSupportMap a α β b C
    have hdirectionLe : FD ≤ D ⊓ LinearMap.ker L := by
      simpa only [FD, D, L] using
        liftedDirection_le_inf_ker
          a α β b C (isFacetOf_iff.mp hfacet).1
    have hfacetCodim : Module.finrank ℝ ↥FD + 1 = Module.finrank ℝ ↥D := by
      simpa only [FD, D] using (isFacetOf_iff.mp hfacet).2.2
    have hsupportCodim :
        Module.finrank ℝ ↥(D ⊓ LinearMap.ker L) + 1 = Module.finrank ℝ ↥D := by
      simpa only [D, L] using
        liftedSupportKer_codim_one
          a α β b C ha_nonneg hC
            (exists_gt_of_cutIndex a C coverOrder hcoverOrder hr)
    have hdirection : FD = D ⊓ LinearMap.ker L := by
      apply Submodule.eq_of_le_of_finrank_eq hdirectionLe
      omega
    rcases exists_support_eval_one
        a α β b C ha_nonneg hC
          (exists_gt_of_cutIndex a C coverOrder hcoverOrder hr) with
      ⟨wCover, hwCoverD, hwCoverOutside, hwCoverEval⟩
    intro i hiC
    by_contra htwo
    have hcontactUnique :
        ∀ {y z : ℝ},
          y ∈ Set.Icc (0 : ℝ) (min (a i) b) →
          α i * y + β i =
            flow_cover_lifting_function
              b (flow_cover_excess a b C) (a ∘ coverOrder) y →
          z ∈ Set.Icc (0 : ℝ) (min (a i) b) →
          α i * z + β i =
            flow_cover_lifting_function
              b (flow_cover_excess a b C) (a ∘ coverOrder) z →
          y = z := by
      intro y z hy hyContact hz hzContact
      by_contra hyz
      exact htwo ⟨y, hy, z, hz, hyz, hyContact, hzContact⟩
    by_cases hcontactExists :
        ∃ y ∈ Set.Icc (0 : ℝ) (min (a i) b),
          α i * y + β i =
            flow_cover_lifting_function
              b (flow_cover_excess a b C) (a ∘ coverOrder) y
    · rcases hcontactExists with ⟨y₀, hy₀, hy₀Contact⟩
      let K : ((Fin n → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] ℝ :=
        ((LinearMap.proj i).comp (LinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ))) -
          y₀ • ((LinearMap.proj i).comp (LinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)))
      have hsourceEq :
          ∀ p ∈ single_node_flow_set a b,
            flow_cover_lifted_value a b C α β p = b → K p = 0 := by
        intro p hp hpTight
        rcases (mem_single_node_flow_set_iff a b p).mp hp with
          ⟨hxBinary, hyNonneg, -, hyCapacity⟩
        rcases hxBinary i with hxi | hxi
        · have hyZero : p.2 i = 0 := by
            have hyUpper := hyCapacity i
            rw [hxi] at hyUpper
            exact le_antisymm (by simpa using hyUpper) (hyNonneg i)
          simp [K, hxi, hyZero]
        · have hyInterval :=
            selectedFlow_mem_cappedInterval a b hp i hxi
          have hyContact :=
            contact_of_tight
              a α β b C coverOrder r ha_nonneg hC hcoverOrder hordered hr hvalid
              hp hpTight i hiC hxi
          have hyEq : p.2 i = y₀ :=
            hcontactUnique hyInterval hyContact hy₀ hy₀Contact
          simp [K, hxi, hyEq]
      have hfaceKer : FD ≤ LinearMap.ker K := by
        simpa only [FD] using
          liftedDirection_le_ker_of_tight
            a α β b C K hglobal hsourceEq
      let e : (Fin n → ℝ) × (Fin n → ℝ) :=
        ((fun _ ↦ (0 : ℝ)), fun j ↦ if j = i then 1 else 0)
      have heD : e ∈ D := by
        simpa [e, D] using
          outsidePair_mem_ambientDirection
            a b C ha_nonneg hC
              (exists_gt_of_cutIndex a C coverOrder hcoverOrder hr)
              hiC (ha_outside_pos i hiC) 0 1
      have heK : K e = 1 := by
        simp [K, e]
      have hwCoverK : K wCover = 0 := by
        rcases hwCoverOutside i hiC with ⟨hwx, hwy⟩
        simp [K, hwx, hwy]
      let v := e - (L e) • wCover
      have hvD : v ∈ D := D.sub_mem heD (D.smul_mem (L e) hwCoverD)
      have hvL : L v = 0 := by
        change L (e - (L e) • wCover) = 0
        rw [LinearMap.map_sub, LinearMap.map_smul, hwCoverEval]
        ring
      have hvK : K v = 1 := by
        simp [v, heK, hwCoverK]
      have hvFD : v ∈ FD := by
        rw [hdirection]
        exact ⟨hvD, hvL⟩
      have hvKZero := hfaceKer hvFD
      change K v = 0 at hvKZero
      rw [hvK] at hvKZero
      exact one_ne_zero hvKZero
    · let K : ((Fin n → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] ℝ :=
        (LinearMap.proj i).comp (LinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ))
      have hsourceEq :
          ∀ p ∈ single_node_flow_set a b,
            flow_cover_lifted_value a b C α β p = b → K p = 0 := by
        intro p hp hpTight
        rcases (mem_single_node_flow_set_iff a b p).mp hp with
          ⟨hxBinary, -, -, -⟩
        rcases hxBinary i with hxi | hxi
        · simp [K, hxi]
        · have hyInterval :=
            selectedFlow_mem_cappedInterval a b hp i hxi
          have hyContact :=
            contact_of_tight
              a α β b C coverOrder r ha_nonneg hC hcoverOrder hordered hr hvalid
              hp hpTight i hiC hxi
          exfalso
          exact hcontactExists ⟨p.2 i, hyInterval, hyContact⟩
      have hfaceKer : FD ≤ LinearMap.ker K := by
        simpa only [FD] using
          liftedDirection_le_ker_of_tight
            a α β b C K hglobal hsourceEq
      let e : (Fin n → ℝ) × (Fin n → ℝ) :=
        ((fun j ↦ if j = i then 1 else 0), fun _ ↦ (0 : ℝ))
      have heD : e ∈ D := by
        simpa [e, D] using
          outsidePair_mem_ambientDirection
            a b C ha_nonneg hC
              (exists_gt_of_cutIndex a C coverOrder hcoverOrder hr)
              hiC (ha_outside_pos i hiC) 1 0
      have heK : K e = 1 := by
        simp [K, e]
      have hwCoverK : K wCover = 0 := by
        exact (hwCoverOutside i hiC).1
      let v := e - (L e) • wCover
      have hvD : v ∈ D := D.sub_mem heD (D.smul_mem (L e) hwCoverD)
      have hvL : L v = 0 := by
        change L (e - (L e) • wCover) = 0
        rw [LinearMap.map_sub, LinearMap.map_smul, hwCoverEval]
        ring
      have hvK : K v = 1 := by
        simp [v, heK, hwCoverK]
      have hvFD : v ∈ FD := by
        rw [hdirection]
        exact ⟨hvD, hvL⟩
      have hvKZero := hfaceKer hvFD
      change K v = 0 at hvKZero
      rw [hvK] at hvKZero
      exact one_ne_zero hvKZero
  · intro hcontacts
    have hzeroFacet :=
      zeroLiftFacet_of_cutIndex
        a b C coverOrder r ha_nonneg hC hcoverOrder hr
    rcases (isFacetOf_iff.mp hzeroFacet.2).1 with ⟨q₀, hq₀F⟩
    let q := pairProjection C q₀
    have hqF : q ∈ flow_cover_lifted_face a b C α β b :=
      pairProjection_mem_liftedFace a α β b C hq₀F
    rw [isFacetOf_iff]
    refine ⟨⟨q, hqF⟩, ?_, ?_⟩
    · -- Validity identifies the equality slice as the exposed face of the lifted support map.
      exact liftedFace_isExposed
        a α β b C coverOrder r ha_nonneg hC hcoverOrder hr hglobal
    · let D : Submodule ℝ ((Fin n → ℝ) × (Fin n → ℝ)) :=
        (affineSpan ℝ (convexHull ℝ (single_node_flow_set a b))).direction
      let L : ((Fin n → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] ℝ :=
        liftedSupportMap a α β b C
      have hdirection :
          (affineSpan ℝ (flow_cover_lifted_face a b C α β b)).direction =
            D ⊓ LinearMap.ker L := by
        simpa [D, L] using
          liftedDirection_eq_inf_ker_of_contacts
            a α β b C coverOrder r ha_nonneg hC hcoverOrder hordered hr hcontacts
      have hcodim :
          Module.finrank ℝ ↥(D ⊓ LinearMap.ker L) + 1 = Module.finrank ℝ ↥D := by
        simpa [D, L] using
          liftedSupportKer_codim_one
            a α β b C ha_nonneg hC
              (exists_gt_of_cutIndex a C coverOrder hcoverOrder hr)
      rw [hdirection]
      exact hcodim

/-- The lifted inequality is a facet exactly when every outside coordinate supplies capped one-
step lifting data. -/
theorem liftedFacet_iff_all_cappedCriteria
    (a α β : Fin n → ℝ)
    (b : ℝ)
    (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n)
    (r : ℕ)
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (ha_outside_pos : ∀ i, i ∉ C → 0 < a i)
    (hC : IsFlowCover a b C)
    (hcoverOrder : enumerates C coverOrder)
    (hordered : Antitone fun h : Fin C.card ↦ a (coverOrder h))
    (hr : isCutIndex a C coverOrder (flow_cover_excess a b C) r) :
    flow_cover_lifted_inequality_facet_defining a b C α β b ↔
      ∀ i, i ∉ C →
        OneStepLifting.cappedCriterion
          b
          (a i)
          (flow_cover_lifting_function b (flow_cover_excess a b C) (a ∘ coverOrder))
          (α i)
          (β i) := by
  rw [flow_cover_lifted_inequality_facet_defining_iff]
  constructor
  · rintro ⟨hglobal, hfacet⟩
    have hvalid :=
      (liftedValid_iff_all_cappedValid
        a α β b C coverOrder r ha_nonneg hC hcoverOrder hordered hr).mp hglobal
    have hcontacts :=
      (isFacet_iff_all_cappedContacts
        a α β b C coverOrder r ha_nonneg ha_outside_pos hC hcoverOrder hordered hr hvalid).mp
        hfacet
    intro i hiC
    -- Facetness supplies the contact half, while global validity supplies the interval half.
    exact ⟨hvalid i hiC, hcontacts i hiC⟩
  · intro hall
    have hvalid :
        ∀ i, i ∉ C →
          ∀ y ∈ Set.Icc (0 : ℝ) (min (a i) b),
            α i * y + β i ≤
              flow_cover_lifting_function
                b (flow_cover_excess a b C) (a ∘ coverOrder) y := by
      intro i hiC
      exact (hall i hiC).1
    have hcontacts :
        ∀ i, i ∉ C →
          ∃ y' ∈ Set.Icc (0 : ℝ) (min (a i) b),
            ∃ y'' ∈ Set.Icc (0 : ℝ) (min (a i) b),
              y' ≠ y'' ∧
                α i * y' + β i =
                  flow_cover_lifting_function
                    b (flow_cover_excess a b C) (a ∘ coverOrder) y' ∧
                α i * y'' + β i =
                  flow_cover_lifting_function
                    b (flow_cover_excess a b C) (a ∘ coverOrder) y'' := by
      intro i hiC
      exact (hall i hiC).2
    constructor
    · -- The analytic validity half is now fully discharged by the global/local equivalence.
      exact
        (liftedValid_iff_all_cappedValid
          a α β b C coverOrder r ha_nonneg hC hcoverOrder hordered hr).mpr hvalid
    · -- The two-contact rank characterization supplies the remaining facet half.
      exact
        (isFacet_iff_all_cappedContacts
          a α β b C coverOrder r ha_nonneg ha_outside_pos hC hcoverOrder hordered hr hvalid).mpr
          hcontacts

/-- For a nonnegative single-node flow model, an enumerated, nonincreasing flow cover with a cut
at its excess, and outside capacities in `(0, b]`, the lifted inequality at budget `b` defines a
facet exactly when every outside coefficient pair is admissible. -/
theorem liftedFacet_iff_admissible
    (a α β : Fin n → ℝ)
    (b : ℝ)
    (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n)
    (r : ℕ)
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (ha_outside_pos : ∀ i, i ∉ C → 0 < a i)
    (ha_outside_le_b : ∀ i, i ∉ C → a i ≤ b)
    (hC : IsFlowCover a b C)
    (hcoverOrder : enumerates C coverOrder)
    (hordered : Antitone fun h : Fin C.card ↦ a (coverOrder h))
    (hr : isCutIndex a C coverOrder (flow_cover_excess a b C) r) :
    flow_cover_lifted_inequality_facet_defining a b C α β b ↔
      ∀ i, i ∉ C → OrderedFlowCover.admissiblePair a b C coverOrder r i (α i) (β i) := by
  -- Route correction: the capped interval bridge matches the source interval once every outside
  -- capacity is normalized by `a i ≤ b`.
  rw [liftedFacet_iff_all_cappedCriteria
    a α β b C coverOrder r ha_nonneg ha_outside_pos hC hcoverOrder hordered hr]
  constructor
  · intro hall i hi
    -- Convert the capped one-step data supplied by the global facet bridge to the source family.
    exact
      (admissiblePair_iff_cappedCriterion
        a b C coverOrder r i (α i) (β i) ha_nonneg (ha_outside_pos i hi) (ha_outside_le_b i hi)
        hC hcoverOrder hordered hr).mpr (hall i hi)
  · intro hall i hi
    -- Convert each source family back to the capped data consumed by the global facet bridge.
    exact
      (admissiblePair_iff_cappedCriterion
        a b C coverOrder r i (α i) (β i) ha_nonneg (ha_outside_pos i hi) (ha_outside_le_b i hi)
        hC hcoverOrder hordered hr).mp (hall i hi)

end OrderedFlowCover
