module

public import ReasLib.Analysis.Convex.Polyhedral
public import ReasLib.Optimization.IntegerProgramming.FlowCover
public import ReasLib.Optimization.IntegerProgramming.OrderedFlowCover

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

end OrderedFlowCover
