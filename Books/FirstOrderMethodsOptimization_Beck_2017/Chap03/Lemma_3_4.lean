import Mathlib.Analysis.InnerProductSpace.PiL2
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_7
import ReasLib.Analysis.Optimization.ValueFunction

noncomputable section

universe u

section

variable {E : Type u} [AddCommMonoid E] [Module ℝ E]
variable {m p : ℕ}

#check (_root_.value_function_feasible_set :
    ∀ (X : Set E) (g : Fin m → E → EReal)
    (A : E →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin p))
    (u : EuclideanSpace ℝ (Fin m)) (t : EuclideanSpace ℝ (Fin p)),
    Set E)

/- Lemma 3.4: membership in the perturbation feasible set. -/
#check (_root_.mem_value_function_feasible_set :
    ∀ (X : Set E) (g : Fin m → E → EReal)
    (A : E →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin p))
    (u : EuclideanSpace ℝ (Fin m)) (t : EuclideanSpace ℝ (Fin p)) (x : E),
    x ∈ value_function_feasible_set X g A b u t ↔
      x ∈ X ∧ (∀ i : Fin m, g i x ≤ (u i : EReal)) ∧ A x + b = t)

#check (_root_.value_function :
    ∀ (X : Set E) (f : E → EReal) (g : Fin m → E → EReal)
    (A : E →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin p)),
    (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p)) → EReal)

#check (_root_.value_function_apply :
    ∀ (X : Set E) (f : E → EReal) (g : Fin m → E → EReal)
    (A : E →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin p))
    (u : EuclideanSpace ℝ (Fin m)) (t : EuclideanSpace ℝ (Fin p)),
    value_function X f g A b (u, t) =
      sInf (f '' value_function_feasible_set X g A b u t))

#check (_root_.value_function_feasible_set_mono_u :
    ∀ (X : Set E) (g : Fin m → E → EReal)
    (A : E →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin p))
    {u w : EuclideanSpace ℝ (Fin m)} {t : EuclideanSpace ℝ (Fin p)} (huw : ∀ i : Fin m, u i ≤ w i),
    value_function_feasible_set X g A b u t ⊆ value_function_feasible_set X g A b w t)

#check (_root_.value_function_antitone_u :
    ∀ (X : Set E) (f : E → EReal) (g : Fin m → E → EReal)
    (A : E →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin p))
    {u w : EuclideanSpace ℝ (Fin m)} {t : EuclideanSpace ℝ (Fin p)} (huw : ∀ i : Fin m, u i ≤ w i),
    value_function X f g A b (u, t) ≥ value_function X f g A b (w, t))

#check (_root_.nonempty_of_mem_effective_domain_value_function :
    ∀ (X : Set E) (f : E → EReal) (g : Fin m → E → EReal)
    (A : E →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin p))
    {u : EuclideanSpace ℝ (Fin m)} {t : EuclideanSpace ℝ (Fin p)}
    (huvt : (u, t) ∈ effective_domain (value_function X f g A b)),
    X.Nonempty)

#check (_root_.value_function_nonempty_of_proper :
    ∀ (X : Set E) (f : E → EReal) (g : Fin m → E → EReal)
    (A : E →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin p))
    (hv_proper : IsProperExtendedRealFunction (value_function X f g A b)),
    X.Nonempty)

#check (_root_.jointFeasibleObjective :
    ∀ (X : Set E) (f : E → EReal) (g : Fin m → E → EReal)
    (A : E →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin p)),
    (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p)) × E → EReal)

#check (_root_.mem_jointFeasibleObjective_epigraph_iff :
    ∀ (X : Set E) (f : E → EReal) (g : Fin m → E → EReal)
    (A : E →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin p))
    (u : EuclideanSpace ℝ (Fin m)) (t : EuclideanSpace ℝ (Fin p)) (x : E) (r : ℝ),
    jointFeasibleObjective X f g A b ((u, t), x) ≤ (r : EReal) ↔
      x ∈ value_function_feasible_set X g A b u t ∧ f x ≤ (r : EReal))

#check (_root_.affineConstraint_combo_eq :
    ∀ (A : E →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin p))
    {α β : ℝ} (hαβ : α + β = 1)
    {x₁ x₂ : E} {t₁ t₂ : EuclideanSpace ℝ (Fin p)}
    (hx₁ : A x₁ + b = t₁) (hx₂ : A x₂ + b = t₂),
    A (α • x₁ + β • x₂) + b = α • t₁ + β • t₂)

#check (_root_.combo_mem_valueFunctionFeasibleSet :
    ∀ (X : Set E) (g : Fin m → E → EReal)
    (A : E →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin p))
    (hg_convex : ∀ i : Fin m, is_convex_function (g i))
    (hX_convex : Convex ℝ X)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    {u₁ u₂ : EuclideanSpace ℝ (Fin m)} {t₁ t₂ : EuclideanSpace ℝ (Fin p)} {x₁ x₂ : E}
    (hx₁ : x₁ ∈ value_function_feasible_set X g A b u₁ t₁)
    (hx₂ : x₂ ∈ value_function_feasible_set X g A b u₂ t₂),
    α • x₁ + β • x₂ ∈
      value_function_feasible_set X g A b (α • u₁ + β • u₂) (α • t₁ + β • t₂))

#check (_root_.jointFeasibleObjective_isConvex :
    ∀ (X : Set E) (f : E → EReal) (g : Fin m → E → EReal)
    (A : E →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin p))
    (hf_convex : is_convex_function f) (hg_convex : ∀ i : Fin m, is_convex_function (g i))
    (hX_convex : Convex ℝ X),
    is_convex_function (jointFeasibleObjective X f g A b))

#check (_root_.valueFunction_eq_partialInf_jointFeasibleObjective :
    ∀ (X : Set E) (f : E → EReal) (g : Fin m → E → EReal)
    (A : E →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin p))
    (u : EuclideanSpace ℝ (Fin m)) (t : EuclideanSpace ℝ (Fin p)),
    value_function X f g A b (u, t) =
      sInf (Set.range fun x : E ↦ jointFeasibleObjective X f g A b ((u, t), x)))

/- Lemma 3.4: convexity of the perturbation value function. -/
#check (_root_.value_function_is_convex :
    ∀ (X : Set E) (f : E → EReal) (g : Fin m → E → EReal)
    (A : E →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin p))
    (hf_convex : is_convex_function f) (hg_convex : ∀ i : Fin m, is_convex_function (g i))
    (hX_convex : Convex ℝ X),
    is_convex_function (value_function X f g A b))

end
