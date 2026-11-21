module

public import ReasLib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

@[expose] public section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A convex extended-real-valued function that excludes bottom on its effective domain has
a real-valued restriction that is locally Lipschitz on the interior of that domain. -/
theorem convex_function_toReal_locallyLipschitzOn_interior
    (f : E → EReal) (hf : is_convex_function f)
    (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥) :
    LocallyLipschitzOn (interior (effective_domain f)) (fun x ↦ (f x).toReal) :=
  (convexOn_toReal_of_is_convex_function hf h_ne_bot).locallyLipschitzOn_interior

/-- For a convex extended-real-valued function that excludes bottom on its effective domain,
each interior point admits a closed ball contained in the interior on which the real-valued
restriction is Lipschitz. -/
theorem exists_closedBall_lipschitzOnWith_toReal_of_mem_interior
    (f : E → EReal) (x0 : E) (hf : is_convex_function f)
    (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥)
    (hx0 : x0 ∈ interior (effective_domain f)) :
    ∃ ε > 0, ∃ L : NNReal,
      Metric.closedBall x0 ε ⊆ interior (effective_domain f) ∧
      LipschitzOnWith L (fun x ↦ (f x).toReal) (Metric.closedBall x0 ε) := by
  have hloc :
      LocallyLipschitzOn (interior (effective_domain f)) (fun x ↦ (f x).toReal) :=
    convex_function_toReal_locallyLipschitzOn_interior f hf h_ne_bot
  rcases Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds hx0) with ⟨R, hR_pos, hR_subset⟩
  let ε : ℝ := R / 2
  have hε_pos : 0 < ε := by
    dsimp [ε]
    positivity
  have hclosed_subset : Metric.closedBall x0 ε ⊆ interior (effective_domain f) := by
    intro x hx
    exact hR_subset ((Metric.closedBall_subset_ball (half_lt_self hR_pos)) hx)
  have hcompact : IsCompact (Metric.closedBall x0 ε) := isCompact_closedBall x0 ε
  obtain ⟨L, hL⟩ :=
    LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hcompact (hloc.mono hclosed_subset)
  exact ⟨ε, hε_pos, L, hclosed_subset, hL⟩

/-- For a convex extended-real-valued function that excludes bottom on its effective domain,
each interior point admits a positive-radius closed ball in the domain and a positive real
constant bounding the absolute increment of the real-valued restriction by the distance
from the center. -/
theorem convex_function_exists_closedBall_lipschitz_bound_at_interior_point
    (f : E → EReal) (hf : is_convex_function f)
    (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥) (x0 : E)
    (hx0 : x0 ∈ interior (effective_domain f)) :
    ∃ ε > 0, ∃ L > 0,
      Metric.closedBall x0 ε ⊆ effective_domain f ∧
        ∀ x ∈ Metric.closedBall x0 ε,
          |(f x).toReal - (f x0).toReal| ≤ L * ‖x - x0‖ := by
  obtain ⟨ε, hε_pos, L, hclosed_subset, hLip⟩ :=
    exists_closedBall_lipschitzOnWith_toReal_of_mem_interior f x0 hf h_ne_bot hx0
  have hx0_closed : x0 ∈ Metric.closedBall x0 ε := by
    simp [Metric.mem_closedBall, hε_pos.le]
  refine ⟨ε, hε_pos, (L : ℝ) + 1, by positivity, ?_⟩
  constructor
  · intro x hx
    exact interior_subset (hclosed_subset hx)
  · intro x hx
    calc
      |(f x).toReal - (f x0).toReal| ≤ (L : ℝ) * ‖x - x0‖ := by
        simpa [Real.dist_eq, dist_eq_norm] using hLip.dist_le_mul x hx x0 hx0_closed
      _ ≤ ((L : ℝ) + 1) * ‖x - x0‖ := by
        nlinarith [norm_nonneg (x - x0)]

namespace ConvexFunction

/-- A convex extended-real-valued function that excludes bottom on its effective domain is Lipschitz on every compact subset of the interior of that domain, with a strictly positive constant. -/
theorem exists_pos_lipschitzOnWith_toReal_of_isCompact_subset_interior
    {f : E → EReal} (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥)
    (hconvex : is_convex_function f) {X : Set E}
    (hX_compact : IsCompact X) (hX_subset : X ⊆ interior (effective_domain f)) :
    ∃ L : NNReal, 0 < L ∧ LipschitzOnWith L (fun x ↦ (f x).toReal) X := by
  have hloc :
      LocallyLipschitzOn (interior (effective_domain f)) (fun x ↦ (f x).toReal) :=
    (convexOn_toReal_of_is_convex_function hconvex h_ne_bot).locallyLipschitzOn_interior
  obtain ⟨L, hL⟩ :=
    LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hX_compact (hloc.mono hX_subset)
  have hLpos : (0 : NNReal) < L + 1 :=
    lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_left zero_le)
  refine ⟨L + 1, hLpos, hL.weaken ?_⟩
  · exact le_add_of_nonneg_right zero_le_one

end ConvexFunction

notation "convex_function_exists_pos_lipschitzOnWith_toReal_of_isCompact_subset_interior" =>
  ConvexFunction.exists_pos_lipschitzOnWith_toReal_of_isCompact_subset_interior

end
