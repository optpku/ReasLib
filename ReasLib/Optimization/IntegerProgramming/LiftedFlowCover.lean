/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Polyhedral
public import ReasLib.Optimization.IntegerProgramming.FlowCover
public import ReasLib.Optimization.IntegerProgramming.OrderedFlowCover
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Lifted flow-cover inequalities

A lifted flow-cover inequality adds a coefficient pair for the flow and
binary variables of each item outside the cover. The module defines four
admissible coefficient patterns from the ordered cover weights and the
cover excess, and expresses the lifted left-hand side as an affine functional.

Zeroing both variables outside the cover preserves single-node flow
feasibility and its convex hull. This projection sends the equality face of
the original flow-cover inequality into the lifted equality locus at the
same right-hand side.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 7.3.
-/

public section

open scoped BigOperators

namespace OrderedFlowCover

variable {n : ℕ}

/-- The four admissible coefficient patterns for lifting outside the cover, expressed using the
cover excess, the ordered cover coefficients `a_{j_h}`, and their partial sums `μ_h`.
The predicate accepts any index `i : Fin n`. -/
@[expose] def admissiblePair
    (a : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n) (r : ℕ)
    (i : Fin n) (αᵢ βᵢ : ℝ) : Prop :=
  let lam := flow_cover_excess a b C
  let coverWeight := weight C a coverOrder
  let μ := partialSum C a coverOrder
  (αᵢ = 0 ∧ βᵢ = 0) ∨
    (∃ h : ℕ,
      2 ≤ h ∧
        h ≤ r ∧
          μ h - lam ≤ a i ∧
            αᵢ = lam / coverWeight h ∧
              βᵢ =
                lam * (((h - 1 : ℕ) : ℝ) - (μ h - lam) / coverWeight h)) ∨
      (∃ ℓ : ℕ,
        a i > μ ℓ - lam ∧
          (ℓ = r ∨ (ℓ < r ∧ a i ≤ μ ℓ)) ∧
            αᵢ = 1 ∧
              βᵢ = (ℓ : ℝ) * lam - μ ℓ) ∨
        ∃ ℓ : ℕ,
          1 ≤ ℓ ∧
            ℓ < r ∧
            μ ℓ < a i ∧
              a i ≤ μ (ℓ + 1) - lam ∧
                αᵢ = lam / (a i + lam - μ ℓ) ∧
                  βᵢ =
                    (ℓ : ℝ) * lam - (lam * a i) / (a i + lam - μ ℓ)

/-- The left-hand side of the lifted flow-cover inequality is the zero-lifted cover value
`flow_cover_value a b C p` plus the contribution of the lifting coefficients
`(α i, β i)` on `Finset.univ \ C`. -/
@[expose] def flow_cover_lifted_value
    (a : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n)) (α β : Fin n → ℝ)
    (p : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  flow_cover_value a b C p +
    Finset.sum (Finset.univ \ C) (fun i ↦ α i * p.2 i + β i * p.1 i)

/-- `flow_cover_lifted_value a b C α β p` expands to the zero-lifted cover value on `C` plus the
lifting contribution on `Finset.univ \ C`. -/
theorem flow_cover_lifted_value_eq
    (a : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n)) (α β : Fin n → ℝ)
    (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    flow_cover_lifted_value a b C α β p =
      flow_cover_value a b C p +
        Finset.sum (Finset.univ \ C) (fun i ↦ α i * p.2 i + β i * p.1 i) :=
  rfl

/-- With both lifting coefficient functions zero, the lifted flow-cover value equals the
zero-lifted value at every point. -/
theorem flow_cover_lifted_value_zero
    (a : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n))
    (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    flow_cover_lifted_value a b C (fun _ ↦ 0) (fun _ ↦ 0) p = flow_cover_value a b C p := by
  simp [flow_cover_lifted_value]

/-- The equality locus in the convex hull of the single-node flow set consists of the points
where the lifted flow-cover value attains the specified right-hand side `δ`. -/
@[expose] def flow_cover_lifted_face
    (a : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n)) (α β : Fin n → ℝ) (δ : ℝ) :
    Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  {p |
    p ∈ convexHull ℝ (single_node_flow_set a b) ∧
      flow_cover_lifted_value a b C α β p = δ}

/-- Membership in `flow_cover_lifted_face a b C α β δ` means lying in `conv(T)` and meeting the
lifted flow-cover inequality at equality. -/
theorem mem_flow_cover_lifted_face_iff
    (a : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n)) (α β : Fin n → ℝ) (δ : ℝ)
    (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    p ∈ flow_cover_lifted_face a b C α β δ ↔
      p ∈ convexHull ℝ (single_node_flow_set a b) ∧
        flow_cover_lifted_value a b C α β p = δ :=
  Iff.rfl

/-- A lifted flow-cover inequality is facet-defining if it is valid on the convex hull of the
single-node flow set with right-hand side `δ` and its equality locus is a facet of that hull. -/
@[expose] def flow_cover_lifted_inequality_facet_defining
    (a : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n)) (α β : Fin n → ℝ) (δ : ℝ) : Prop :=
  (∀ ⦃p : (Fin n → ℝ) × (Fin n → ℝ)⦄,
      p ∈ convexHull ℝ (single_node_flow_set a b) →
        flow_cover_lifted_value a b C α β p ≤ δ) ∧
    IsFacetOf
      (convexHull ℝ (single_node_flow_set a b))
      (flow_cover_lifted_face a b C α β δ)

/-- `flow_cover_lifted_inequality_facet_defining a b C α β δ` unfolds to validity on `conv(T)`
together with facetness of the corresponding equality face. -/
theorem flow_cover_lifted_inequality_facet_defining_iff
    (a : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n)) (α β : Fin n → ℝ) (δ : ℝ) :
    flow_cover_lifted_inequality_facet_defining a b C α β δ ↔
      (∀ ⦃p : (Fin n → ℝ) × (Fin n → ℝ)⦄,
          p ∈ convexHull ℝ (single_node_flow_set a b) →
            flow_cover_lifted_value a b C α β p ≤ δ) ∧
        IsFacetOf
          (convexHull ℝ (single_node_flow_set a b))
          (flow_cover_lifted_face a b C α β δ) :=
  Iff.rfl

/-- The linear part of the lifted flow-cover functional. -/
@[expose] noncomputable def liftedSupportMap
    (a α β : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n)) :
    ((Fin n → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] ℝ :=
  flowCoverSupportLinearMap a b C +
    ∑ i ∈ Finset.univ \ C,
      (α i • ((LinearMap.proj i).comp (LinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ))) +
        β i • ((LinearMap.proj i).comp (LinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ))))

/-- Evaluation of the canonical lifted support map separates the cover and outside-coordinate
terms. -/
theorem liftedSupportMap_apply
    (a α β : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n))
    (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    liftedSupportMap a α β b C p =
      flowCoverSupportLinearMap a b C p +
        ∑ i ∈ Finset.univ \ C, (α i * p.2 i + β i * p.1 i) := by
  classical
  -- Evaluate each projection in the finite sum, keeping the support-map normal form explicit.
  simp [liftedSupportMap]

/-- The lifted value is its linear support map plus the fixed cover penalty. -/
theorem liftedValue_eq_support_add_const
    (a α β : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n))
    (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    flow_cover_lifted_value a b C α β p =
      liftedSupportMap a α β b C p +
        ∑ j ∈ C, flowCoverSupportCoeff a b C j := by
  classical
  have hbase :
      flow_cover_value a b C p =
        flowCoverSupportLinearMap a b C p +
          ∑ j ∈ C, flowCoverSupportCoeff a b C j := by
    -- Normalize the older support-map theorem to its named linear-map interface.
    simpa [flowCoverSupportLinearMap, flowCoverSupportCoeff] using
      flow_cover_value_eq_linear_part_add_constant a b C p
  -- Substitute both linear-part formulas and reassociate the scalar sums.
  rw [flow_cover_lifted_value_eq, hbase, liftedSupportMap_apply]
  ring

/-- Projection onto the cover coordinates in a single variable block. -/
@[expose] noncomputable def coordinateProjection
    (C : Finset (Fin n)) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  LinearMap.pi (fun i ↦ if i ∈ C then LinearMap.proj i else 0)

/-- Projection of both variable blocks onto the cover coordinates. -/
@[expose] noncomputable def pairProjection
    (C : Finset (Fin n)) :
    ((Fin n → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] ((Fin n → ℝ) × (Fin n → ℝ)) :=
  ((coordinateProjection C).comp
      (LinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ))).prod
    ((coordinateProjection C).comp
      (LinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)))

/-- Zero lifting coefficients cut out exactly the zero-lifted flow-cover face. -/
theorem liftedFace_zero
    (a : Fin n → ℝ)
    (b : ℝ)
    (C : Finset (Fin n)) :
    flow_cover_lifted_face a b C (fun _ ↦ 0) (fun _ ↦ 0) b =
      flow_cover_face a b C := by
  -- Extensionality reduces the face equality to the already-normalized value equality.
  ext p
  rw [mem_flow_cover_lifted_face_iff, mem_flow_cover_face_iff, flow_cover_lifted_value_zero]

/-- The lifted flow-cover value preserves affine combinations. -/
theorem liftedValue_affineCombination
    (a α β : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n))
    (p q : (Fin n → ℝ) × (Fin n → ℝ))
    (u v : ℝ) (huv : u + v = 1) :
    flow_cover_lifted_value a b C α β (u • p + v • q) =
      u * flow_cover_lifted_value a b C α β p +
        v * flow_cover_lifted_value a b C α β q := by
  classical
  have hcoverFlow :
      (∑ j ∈ C, (u • p + v • q).2 j) =
        u * (∑ j ∈ C, p.2 j) + v * (∑ j ∈ C, q.2 j) := by
    simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  have hcoverPenalty :
      (∑ j ∈ C,
          max (a j - flow_cover_excess a b C) 0 * (1 - (u • p + v • q).1 j)) =
        u * (∑ j ∈ C, max (a j - flow_cover_excess a b C) 0 * (1 - p.1 j)) +
          v * (∑ j ∈ C, max (a j - flow_cover_excess a b C) 0 * (1 - q.1 j)) := by
    simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    linear_combination -(max (a i - flow_cover_excess a b C) 0) * huv
  have houtside :
      (Finset.univ \ C).sum
          (fun i ↦ α i * (u • p + v • q).2 i + β i * (u • p + v • q).1 i) =
        u * (Finset.univ \ C).sum (fun i ↦ α i * p.2 i + β i * p.1 i) +
          v * (Finset.univ \ C).sum (fun i ↦ α i * q.2 i + β i * q.1 i) := by
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  -- The three affine pieces now recombine into the two endpoint values.
  simp only [flow_cover_lifted_value, flow_cover_value]
  rw [hcoverFlow, hcoverPenalty, houtside]
  ring

/-- A lifted flow-cover sublevel set is convex. -/
theorem convex_liftedValue_sublevel
    (a α β : Fin n → ℝ) (b δ : ℝ) (C : Finset (Fin n)) :
    Convex ℝ {p | flow_cover_lifted_value a b C α β p ≤ δ} := by
  intro p hp q hq u v hu hv huv
  -- Affinity reduces the sublevel calculation to a convex combination of two scalar bounds.
  change flow_cover_lifted_value a b C α β p ≤ δ at hp
  change flow_cover_lifted_value a b C α β q ≤ δ at hq
  change flow_cover_lifted_value a b C α β (u • p + v • q) ≤ δ
  rw [liftedValue_affineCombination a α β b C p q u v huv]
  calc
    u * flow_cover_lifted_value a b C α β p +
          v * flow_cover_lifted_value a b C α β q ≤
        u * δ + v * δ :=
      add_le_add (mul_le_mul_of_nonneg_left hp hu) (mul_le_mul_of_nonneg_left hq hv)
    _ = δ := by rw [← add_mul, huv, one_mul]

/-- Zeroing both variable blocks outside the cover preserves feasibility of a single-node flow
point. -/
theorem pairProjection_mem_flowSet
    (a : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n))
    {p : (Fin n → ℝ) × (Fin n → ℝ)}
    (hp : p ∈ single_node_flow_set a b) :
    pairProjection C p ∈ single_node_flow_set a b := by
  classical
  rcases (mem_single_node_flow_set_iff a b p).mp hp with
    ⟨hx, hy_nonneg, hy_sum, hy_capacity⟩
  rw [mem_single_node_flow_set_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ C
    · simpa [pairProjection, coordinateProjection, hi] using hx i
    · exact Or.inl (by simp [pairProjection, coordinateProjection, hi])
  · intro i
    by_cases hi : i ∈ C
    · simpa [pairProjection, coordinateProjection, hi] using hy_nonneg i
    · simp [pairProjection, coordinateProjection, hi]
  · have hsum_le :
        ∑ i, (pairProjection C p).2 i ≤ ∑ i, p.2 i := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases hiC : i ∈ C
      · simp [pairProjection, coordinateProjection, hiC]
      · simpa [pairProjection, coordinateProjection, hiC] using hy_nonneg i
    exact hsum_le.trans hy_sum
  · intro i
    by_cases hi : i ∈ C
    · simpa [pairProjection, coordinateProjection, hi] using hy_capacity i
    · simp [pairProjection, coordinateProjection, hi]

/-- The cover projection maps the single-node convex hull into itself. -/
theorem pairProjection_mem_convexHull
    (a : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n))
    {p : (Fin n → ℝ) × (Fin n → ℝ)}
    (hp : p ∈ convexHull ℝ (single_node_flow_set a b)) :
    pairProjection C p ∈ convexHull ℝ (single_node_flow_set a b) := by
  let R := pairProjection (n := n) C
  let P : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    convexHull ℝ (single_node_flow_set a b)
  have hpreimageConvex : Convex ℝ (R ⁻¹' P) := by
    exact (convex_convexHull ℝ (single_node_flow_set a b)).linear_preimage R
  have hgenerators : single_node_flow_set a b ⊆ R ⁻¹' P := by
    intro q hq
    exact subset_convexHull ℝ _ (pairProjection_mem_flowSet a b C hq)
  exact convexHull_min hgenerators hpreimageConvex hp

/-- Projecting a point of the zero-lifted face onto the cover gives a point of every lifted face. -/
theorem pairProjection_mem_liftedFace
    (a α β : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n))
    {p : (Fin n → ℝ) × (Fin n → ℝ)}
    (hp : p ∈ flow_cover_face a b C) :
    pairProjection C p ∈ flow_cover_lifted_face a b C α β b := by
  classical
  have hpData := (mem_flow_cover_face_iff a b C p).mp hp
  rw [mem_flow_cover_lifted_face_iff]
  refine ⟨pairProjection_mem_convexHull a b C hpData.1, ?_⟩
  have hcoverValue :
      flow_cover_value a b C (pairProjection C p) = flow_cover_value a b C p := by
    apply flowCoverValue_eq_of_coverCoordinateAgreement a b C
    · intro j hj
      simp [pairProjection, coordinateProjection, hj]
    · intro j hj
      simp [pairProjection, coordinateProjection, hj]
  rw [flow_cover_lifted_value_eq, hcoverValue, hpData.2]
  have houtside :
      ∑ i ∈ Finset.univ \ C,
          (α i * (pairProjection C p).2 i +
            β i * (pairProjection C p).1 i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hiC : i ∉ C := (Finset.mem_sdiff.mp hi).2
    simp [pairProjection, coordinateProjection, hiC]
  rw [houtside, add_zero]

end OrderedFlowCover
