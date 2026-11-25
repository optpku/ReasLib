module

public import ReasLib.Analysis.Convex.SeparableSum
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import ReasLib.Data.Real.Positive
public import ReasLib.Optimization.Problems.ConvexCompositeSmooth

@[expose] public section

universe u

section

variable {p : ℕ} {Ei : Fin p → Type u}
variable [∀ i, NormedAddCommGroup (Ei i)]
variable [∀ i, NormedSpace ℝ (Ei i)]

/-- A block-separable composite model has proper, lower semicontinuous, convex block terms
continuous on their effective domains. Its smooth term avoids bottom, is lower semicontinuous
with convex effective domain, and has a real-valued restriction differentiable on the interior
of that domain. The effective domain of the separable sum lies in that interior. -/
class IsAlternatingMinimizationCompositeModel
    (f : ((i : Fin p) → Ei i) → EReal)
    (g : (i : Fin p) → Ei i → EReal) : Prop where
  g_proper (i : Fin p) : IsProperExtendedRealFunction (g i)
  g_closed (i : Fin p) : LowerSemicontinuous (g i)
  g_convex (i : Fin p) : is_convex_function (g i)
  g_continuousOn_effective_domain (i : Fin p) :
    ContinuousOn (g i) (effective_domain (g i))
  f_ne_bot (x : (i : Fin p) → Ei i) : f x ≠ ⊥
  f_closed : LowerSemicontinuous f
  f_effective_domain_convex : Convex ℝ (effective_domain f)
  f_toReal_differentiableOn_interior_effective_domain :
    DifferentiableOn ℝ (fun x ↦ (f x).toReal) (interior (effective_domain f))
  g_effective_domain_subset_interior_f_effective_domain :
    effective_domain (separableSum g) ⊆ interior (effective_domain f)

namespace IsAlternatingMinimizationCompositeModel

variable {f : ((i : Fin p) → Ei i) → EReal}
variable {g : (i : Fin p) → Ei i → EReal}

/-- The blockwise properness assumptions and the domain-compatibility clause force
`effective_domain f` to be nonempty. -/
theorem f_effective_domain_nonempty
    (h : IsAlternatingMinimizationCompositeModel f g) :
    (effective_domain f).Nonempty := by
  rcases (separableSum_proper g h.g_proper).effective_domain_nonempty with ⟨x, hx⟩
  exact ⟨x, interior_subset (h.g_effective_domain_subset_interior_f_effective_domain hx)⟩

/-- The smooth term of a block-separable composite model is proper. -/
theorem f_proper
    (h : IsAlternatingMinimizationCompositeModel f g) :
    IsProperExtendedRealFunction f where
  ne_bot := h.f_ne_bot
  effective_domain_nonempty := h.f_effective_domain_nonempty

/-- A block-separable composite model induces properness of its smooth term. -/
theorem instIsProperExtendedRealFunction
    (h : IsAlternatingMinimizationCompositeModel f g) :
    IsProperExtendedRealFunction f :=
  h.f_proper

end IsAlternatingMinimizationCompositeModel

end

section

variable {p : ℕ} {Ei : Fin p → Type u}
variable [∀ i, NormedAddCommGroup (Ei i)] [∀ i, NormedSpace ℝ (Ei i)]

/-- A finite-block convex-rate problem has a proper, lower semicontinuous, convex separable
penalty and a convex, globally `Lf`-smooth real-valued term `f`. The objective
`f.toEReal + separableSum g` has nonempty minimizer set `XStar` and real optimal value
`FOpt`. For each positive level, a single positive radius bounds the distance from every
point in that sublevel to every minimizer. -/
class IsAlternatingMinimizationConvexRateProblem
    (f : ((i : Fin p) → Ei i) → ℝ) (g : ∀ i : Fin p, Ei i → EReal)
    (XStar : outParam (Set ((i : Fin p) → Ei i))) (FOpt : outParam ℝ)
    (Lf : outParam NNReal) : Prop
    extends IsFastProximalGradientProblem f (separableSum g) XStar FOpt Lf where
  bounded_sublevel_distance_to_each_optimal_point (α : PosReal) :
    ∃ Rα : PosReal, ∀ {x xStar : (i : Fin p) → Ei i},
      (f.toEReal + separableSum g) x ≤ ((α : ℝ) : EReal) →
      xStar ∈ XStar →
      ‖x - xStar‖ ≤ (Rα : ℝ)

namespace IsAlternatingMinimizationConvexRateProblem

open Metric

variable {f : ((i : Fin p) → Ei i) → ℝ} {g : ∀ i : Fin p, Ei i → EReal}
variable {XStar : Set ((i : Fin p) → Ei i)} {FOpt : ℝ} {Lf : NNReal}

/-- A finite-block convex-rate problem gives a composite smooth minimization problem
with smooth term `f.toEReal` and aggregate regularizer `separableSum g`. -/
theorem toIsCompositeSmoothMinimizationProblem
    (h : IsAlternatingMinimizationConvexRateProblem f g XStar FOpt Lf) :
    IsCompositeSmoothMinimizationProblem f.toEReal (separableSum g) XStar FOpt Lf :=
  h.toIsFastProximalGradientProblem.toIsCompositeSmoothMinimizationProblem

/-- A finite-block convex-rate problem supplies the composite smooth minimization
instance for `f.toEReal` and `separableSum g`. -/
instance instCompositeSmooth
    [h : IsAlternatingMinimizationConvexRateProblem f g XStar FOpt Lf] :
    IsCompositeSmoothMinimizationProblem f.toEReal (separableSum g) XStar FOpt Lf :=
  h.toIsCompositeSmoothMinimizationProblem

/-- A finite-block convex-rate problem gives a convex composite smooth minimization
problem with smooth term `f.toEReal` and aggregate regularizer `separableSum g`. -/
theorem toIsConvexCompositeSmoothMinimizationProblem
    (h : IsAlternatingMinimizationConvexRateProblem f g XStar FOpt Lf) :
    IsConvexCompositeSmoothMinimizationProblem f.toEReal (separableSum g) XStar FOpt Lf :=
  h.toIsFastProximalGradientProblem.toIsConvexCompositeSmoothMinimizationProblem

/-- A finite-block convex-rate problem supplies the convex composite smooth
minimization instance for `f.toEReal` and `separableSum g`. -/
instance instConvexCompositeSmooth
    [h : IsAlternatingMinimizationConvexRateProblem f g XStar FOpt Lf] :
    IsConvexCompositeSmoothMinimizationProblem f.toEReal (separableSum g) XStar FOpt Lf :=
  h.toIsConvexCompositeSmoothMinimizationProblem

/-- At each positive objective level, the pairwise radius also bounds the distance
from every point in the sublevel to the nonempty minimizer set. -/
theorem bounded_sublevel_distance_to_optimal_set
    (h : IsAlternatingMinimizationConvexRateProblem f g XStar FOpt Lf)
    (α : PosReal) :
    ∃ Rα : PosReal,
      ∀ ⦃x : (i : Fin p) → Ei i⦄,
        (f.toEReal + separableSum g) x ≤ ((α : ℝ) : EReal) → infDist x XStar ≤ Rα := by
  -- Compare with one minimizer to apply the pairwise radius.
  rcases h.bounded_sublevel_distance_to_each_optimal_point α with ⟨Rα, hRα⟩
  refine ⟨Rα, ?_⟩
  intro x hx
  rcases h.optimal_set_nonempty with ⟨xStar, hxStar⟩
  refine (infDist_le_dist_of_mem hxStar).trans ?_
  simpa [dist_eq_norm] using hRα hx hxStar

/-- If the objective at `x0` is at most a positive level, one positive radius bounds the
distance from every point in the sublevel of `x0` to every minimizer. -/
theorem bounded_initial_sublevel_distance_to_each_optimal_point
    (h : IsAlternatingMinimizationConvexRateProblem f g XStar FOpt Lf)
    {x0 : (i : Fin p) → Ei i} {α : PosReal}
    (hx0 : (f.toEReal + separableSum g) x0 ≤ ((α : ℝ) : EReal)) :
    ∃ Rα : PosReal,
      ∀ {x xStar : (i : Fin p) → Ei i},
        (f.toEReal + separableSum g) x ≤ (f.toEReal + separableSum g) x0 →
        xStar ∈ XStar →
        ‖x - xStar‖ ≤ (Rα : ℝ) := by
  -- Every point in the sublevel of `x0` is also in the sublevel at level `α`.
  rcases h.bounded_sublevel_distance_to_each_optimal_point α with ⟨Rα, hRα⟩
  refine ⟨Rα, ?_⟩
  intro x xStar hx hxStar
  exact hRα (hx.trans hx0) hxStar

/-- If the objective at `x0` is at most a positive level, one positive radius bounds the
distance from every point in the sublevel of `x0` to the nonempty minimizer set. -/
theorem bounded_initial_sublevel_distance_to_optimal_set
    (h : IsAlternatingMinimizationConvexRateProblem f g XStar FOpt Lf)
    {x0 : (i : Fin p) → Ei i} {α : PosReal}
    (hx0 : (f.toEReal + separableSum g) x0 ≤ ((α : ℝ) : EReal)) :
    ∃ Rα : PosReal,
      ∀ ⦃x : (i : Fin p) → Ei i⦄,
        (f.toEReal + separableSum g) x ≤ (f.toEReal + separableSum g) x0 →
        infDist x XStar ≤ Rα := by
  rcases h.bounded_initial_sublevel_distance_to_each_optimal_point hx0 with ⟨Rα, hRα⟩
  refine ⟨Rα, ?_⟩
  intro x hx
  rcases h.optimal_set_nonempty with ⟨xStar, hxStar⟩
  refine (infDist_le_dist_of_mem hxStar).trans ?_
  simpa [dist_eq_norm] using hRα hx hxStar


end IsAlternatingMinimizationConvexRateProblem

end
