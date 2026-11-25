module

public import ReasLib.Analysis.Convex.LogSumExp
public import ReasLib.Analysis.Convex.Perspective
public import ReasLib.Analysis.Convex.WithTopFunction

@[expose] public section

noncomputable section

universe v

variable {ι : Type v} [Fintype ι]

/-- The positive-scale perspective epigraph of finite-family log-sum-exp consists of triples
`(x, t, τ)` with `τ > 0` and `τ * logSumExp (τ⁻¹ • x) ≤ t`. It is the constrained epigraph
of the perspective transform, pulled back along `(x, t, τ) ↦ ((τ, x), t)`. -/
def logSumExpEpigraphCone : Set (EuclideanSpace ℝ ι × ℝ × ℝ) :=
  (fun p : EuclideanSpace ℝ ι × ℝ × ℝ ↦ ((p.2.2, p.1), p.2.1)) ⁻¹'
    constrainedEpigraph
      (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ ι)))
      (fun z : ℝ × EuclideanSpace ℝ ι ↦ (perspectiveTransform logSumExp z : WithTop ℝ))

/-- A triple `(x, t, τ)` lies in `logSumExpEpigraphCone` exactly when `τ > 0` and
`τ * logSumExp (τ⁻¹ • x) ≤ t`. -/
theorem mem_logSumExpEpigraphCone_iff (x : EuclideanSpace ℝ ι) (t τ : ℝ) :
    (x, t, τ) ∈ logSumExpEpigraphCone ↔
      0 < τ ∧ τ * logSumExp (τ⁻¹ • x) ≤ t := by
  rw [logSumExpEpigraphCone, Set.mem_preimage, mem_constrainedEpigraph_iff]
  simp only [Set.mem_prod, Set.mem_Ioi, Set.mem_univ, and_true]
  constructor
  · rintro ⟨hτ, ht⟩
    refine ⟨hτ, ?_⟩
    rw [perspectiveTransform_apply_of_pos logSumExp (z := (τ, x)) hτ, WithTop.coe_le_coe] at ht
    exact ht
  · rintro ⟨hτ, ht⟩
    refine ⟨hτ, ?_⟩
    rw [perspectiveTransform_apply_of_pos logSumExp (z := (τ, x)) hτ, WithTop.coe_le_coe]
    exact ht
