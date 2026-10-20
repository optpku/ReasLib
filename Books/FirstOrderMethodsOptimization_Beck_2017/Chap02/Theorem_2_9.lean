module

public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_7
public import ReasLib.Analysis.Convex.Lipschitz

@[expose] public section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/- Companion bridge for Theorem 2.9: if a convex extended-real-valued function never takes the
value `⊥` on its effective domain, then its finite-valued restriction
`x ↦ (f x).toReal` is locally Lipschitz on `interior (effective_domain f)`. -/
#check (convex_function_toReal_locallyLipschitzOn_interior :
  ∀ (f : E → EReal) (hf : is_convex_function f)
    (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥),
    LocallyLipschitzOn (interior (effective_domain f)) (fun x ↦ (f x).toReal))

/- Companion bridge for Theorem 2.9: an interior point of `effective_domain f` admits a closed
ball neighborhood contained in `interior (effective_domain f)` on which `x ↦ (f x).toReal` is
Lipschitz. -/
#check (exists_closedBall_lipschitzOnWith_toReal_of_mem_interior :
  ∀ (f : E → EReal) (x0 : E) (hf : is_convex_function f)
    (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥)
    (hx0 : x0 ∈ interior (effective_domain f)),
    ∃ ε > 0, ∃ L : NNReal,
      Metric.closedBall x0 ε ⊆ interior (effective_domain f) ∧
      LipschitzOnWith L (fun x ↦ (f x).toReal) (Metric.closedBall x0 ε))

/- Theorem 2.9: a convex extended-real-valued function is locally Lipschitz at every point of the
interior of its effective domain, in the sense that some closed ball around the point is contained
in the domain and satisfies the estimate `|(f x).toReal - (f x0).toReal| ≤ L * ‖x - x0‖`. -/
#check (convex_function_exists_closedBall_lipschitz_bound_at_interior_point :
  ∀ (f : E → EReal) (hf : is_convex_function f)
    (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥) (x0 : E)
    (hx0 : x0 ∈ interior (effective_domain f)),
    ∃ ε > 0, ∃ L > 0,
      Metric.closedBall x0 ε ⊆ effective_domain f ∧
        ∀ x ∈ Metric.closedBall x0 ε,
          |(f x).toReal - (f x0).toReal| ≤ L * ‖x - x0‖)

end
