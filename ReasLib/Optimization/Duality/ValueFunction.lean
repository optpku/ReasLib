/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import ReasLib.Analysis.Convex.PartialInfimum
public import ReasLib.LinearAlgebra.LinearMap

/-!
# The perturbation value function of a constrained problem

The perturbation value at `(u, t)` is the infimum of the objective over base
points satisfying the inequality bounds `gᵢ(x) ≤ uᵢ` and the affine equality
`Ax + b = t`. For fixed `t`, relaxing the inequality bounds can only decrease
the value. When the objective, inequality functions, and base set are
convex, the value function is convex as the partial infimum of the jointly
convex constrained objective.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 3.
-/

@[expose] public section

noncomputable section

universe u

section

variable {E : Type u} [AddCommMonoid E] [Module ℝ E]
variable {m p : ℕ}

/-- The perturbation feasible set consists of points of `X` satisfying every inequality
constraint and the affine equality `A x + b = t`. -/
def value_function_feasible_set (X : Set E) (g : Fin m → E → EReal)
    (A : E →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin p))
    (u : EuclideanSpace ℝ (Fin m)) (t : EuclideanSpace ℝ (Fin p)) : Set E :=
  {x | x ∈ X ∧ (∀ i : Fin m, g i x ≤ (u i : EReal)) ∧ A x + b = t}

/-- Membership in the perturbation feasible set is equivalent to membership in `X`, all
inequality constraints, and the affine equality constraint. -/
@[simp] theorem mem_value_function_feasible_set (X : Set E) (g : Fin m → E → EReal)
    (A : E →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin p))
    (u : EuclideanSpace ℝ (Fin m)) (t : EuclideanSpace ℝ (Fin p)) (x : E) :
    x ∈ value_function_feasible_set X g A b u t ↔
      x ∈ X ∧ (∀ i : Fin m, g i x ≤ (u i : EReal)) ∧ A x + b = t :=
  Iff.rfl

/-- The perturbation value function is the infimum of the objective over each perturbation
feasible set. -/
def value_function (X : Set E) (f : E → EReal) (g : Fin m → E → EReal)
    (A : E →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin p)) :
    (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p)) → EReal :=
  Function.uncurry fun u t ↦ sInf (f '' value_function_feasible_set X g A b u t)

/-- Evaluating the perturbation value function gives the infimum of the objective over the
corresponding feasible set. -/
@[simp] theorem value_function_apply (X : Set E) (f : E → EReal) (g : Fin m → E → EReal)
    (A : E →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin p))
    (u : EuclideanSpace ℝ (Fin m)) (t : EuclideanSpace ℝ (Fin p)) :
    value_function X f g A b (u, t) =
      sInf (f '' value_function_feasible_set X g A b u t) :=
  rfl

/-- Relaxing the inequality bounds enlarges the perturbation feasible set. -/
theorem value_function_feasible_set_mono_u (X : Set E) (g : Fin m → E → EReal)
    (A : E →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin p))
    {u w : EuclideanSpace ℝ (Fin m)} {t : EuclideanSpace ℝ (Fin p)} (huw : ∀ i : Fin m, u i ≤ w i) :
    value_function_feasible_set X g A b u t ⊆ value_function_feasible_set X g A b w t := by
  intro x hx
  rcases (mem_value_function_feasible_set X g A b u t x).1 hx with ⟨hxX, hxg, hxt⟩
  exact (mem_value_function_feasible_set X g A b w t x).2
    ⟨hxX, fun i ↦ (hxg i).trans <| by exact_mod_cast huw i, hxt⟩

/-- For a fixed equality perturbation, the perturbation value function is antitone in the
inequality bounds. -/
theorem value_function_antitone_u (X : Set E) (f : E → EReal) (g : Fin m → E → EReal)
    (A : E →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin p))
    {u w : EuclideanSpace ℝ (Fin m)} {t : EuclideanSpace ℝ (Fin p)} (huw : ∀ i : Fin m, u i ≤ w i) :
    value_function X f g A b (u, t) ≥ value_function X f g A b (w, t) := by
  rw [value_function_apply, value_function_apply]
  refine sInf_le_sInf ?_
  intro y hy
  rcases hy with ⟨x, hx, rfl⟩
  exact ⟨x, value_function_feasible_set_mono_u X g A b huw hx, rfl⟩

/-- An effective-domain point of the perturbation value function implies nonemptiness of
the base constraint set. -/
theorem nonempty_of_mem_effective_domain_value_function
    (X : Set E) (f : E → EReal) (g : Fin m → E → EReal)
    (A : E →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin p))
    {u : EuclideanSpace ℝ (Fin m)} {t : EuclideanSpace ℝ (Fin p)}
    (huvt : (u, t) ∈ effective_domain (value_function X f g A b)) :
    X.Nonempty := by
  rw [mem_effective_domain, value_function_apply] at huvt
  by_contra hX
  have hX_empty : X = ∅ := Set.not_nonempty_iff_eq_empty.mp hX
  have hfeasible_empty : value_function_feasible_set X g A b u t = ∅ := by
    ext x
    simp [value_function_feasible_set, hX_empty]
  simp [hfeasible_empty] at huvt

/-- Properness of the perturbation value function implies nonemptiness of the base
constraint set. -/
theorem value_function_nonempty_of_proper
    (X : Set E) (f : E → EReal) (g : Fin m → E → EReal)
    (A : E →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin p))
    (hv_proper : IsProperExtendedRealFunction (value_function X f g A b)) :
    X.Nonempty := by
  obtain ⟨⟨u, t⟩, huvt⟩ := hv_proper.effective_domain_nonempty
  exact nonempty_of_mem_effective_domain_value_function X f g A b huvt

/-- The joint constrained objective equals `f x` at feasible perturbation-point pairs and
positive infinity elsewhere. -/
def jointFeasibleObjective (X : Set E) (f : E → EReal) (g : Fin m → E → EReal)
    (A : E →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin p)) :
    (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p)) × E → EReal :=
  open scoped Classical in
  fun z ↦
    if z.2 ∈ value_function_feasible_set X g A b z.1.1 z.1.2 then
      f z.2
    else
      ⊤

/-- A perturbation-point pair belongs to the real epigraph of the joint constrained objective
exactly when it is feasible and its objective value lies below the real height. -/
theorem mem_jointFeasibleObjective_epigraph_iff
    (X : Set E) (f : E → EReal) (g : Fin m → E → EReal)
    (A : E →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin p))
    (u : EuclideanSpace ℝ (Fin m)) (t : EuclideanSpace ℝ (Fin p)) (x : E) (r : ℝ) :
    jointFeasibleObjective X f g A b ((u, t), x) ≤ (r : EReal) ↔
      x ∈ value_function_feasible_set X g A b u t ∧ f x ≤ (r : EReal) := by
  classical
  by_cases hx : x ∈ value_function_feasible_set X g A b u t
  · simp [jointFeasibleObjective, hx]
  · simp [jointFeasibleObjective, hx]

/-- Convex base and inequality constraints preserve feasibility under simultaneous convex
combinations of primal points and perturbation parameters. -/
theorem combo_mem_valueFunctionFeasibleSet
    (X : Set E) (g : Fin m → E → EReal)
    (A : E →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin p))
    (hg_convex : ∀ i : Fin m, is_convex_function (g i))
    (hX_convex : Convex ℝ X)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    {u₁ u₂ : EuclideanSpace ℝ (Fin m)} {t₁ t₂ : EuclideanSpace ℝ (Fin p)} {x₁ x₂ : E}
    (hx₁ : x₁ ∈ value_function_feasible_set X g A b u₁ t₁)
    (hx₂ : x₂ ∈ value_function_feasible_set X g A b u₂ t₂) :
    α • x₁ + β • x₂ ∈
      value_function_feasible_set X g A b (α • u₁ + β • u₂) (α • t₁ + β • t₂) := by
  rcases (mem_value_function_feasible_set X g A b u₁ t₁ x₁).1 hx₁ with ⟨hx₁X, hx₁g, hx₁eq⟩
  rcases (mem_value_function_feasible_set X g A b u₂ t₂ x₂).1 hx₂ with ⟨hx₂X, hx₂g, hx₂eq⟩
  refine (mem_value_function_feasible_set X g A b (α • u₁ + β • u₂) (α • t₁ + β • t₂)
    (α • x₁ + β • x₂)).2 ?_
  refine ⟨?_, ?_, ?_⟩
  ·
    exact hX_convex hx₁X hx₂X hα hβ hαβ
  ·
    intro i
    have hgi_epigraph : Convex ℝ {p : E × ℝ | g i p.1 ≤ (p.2 : EReal)} :=
      (is_convex_function_iff_convex_real_epigraph (g i)).mp (hg_convex i)
    have hx₁_mem : (x₁, u₁ i) ∈ {p : E × ℝ | g i p.1 ≤ (p.2 : EReal)} := hx₁g i
    have hx₂_mem : (x₂, u₂ i) ∈ {p : E × ℝ | g i p.1 ≤ (p.2 : EReal)} := hx₂g i
    simpa [Prod.smul_mk, Prod.mk_add_mk] using
      (convex_iff_add_mem.mp hgi_epigraph) hx₁_mem hx₂_mem hα hβ hαβ
  ·
    exact affineConstraint_combo_eq A b hαβ hx₁eq hx₂eq

/-- The joint constrained objective is convex when the objective, inequality constraints,
and base constraint set are convex. -/
theorem jointFeasibleObjective_isConvex
    (X : Set E) (f : E → EReal) (g : Fin m → E → EReal)
    (A : E →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin p))
    (hf_convex : is_convex_function f) (hg_convex : ∀ i : Fin m, is_convex_function (g i))
    (hX_convex : Convex ℝ X) :
    is_convex_function (jointFeasibleObjective X f g A b) := by
  rw [is_convex_function_iff_convex_real_epigraph]
  rw [convex_iff_add_mem]
  intro p₁ hp₁ p₂ hp₂ α β hα hβ hαβ
  rcases p₁ with ⟨⟨⟨u₁, t₁⟩, x₁⟩, r₁⟩
  rcases p₂ with ⟨⟨⟨u₂, t₂⟩, x₂⟩, r₂⟩
  have hp₁' := (mem_jointFeasibleObjective_epigraph_iff X f g A b u₁ t₁ x₁ r₁).1 hp₁
  have hp₂' := (mem_jointFeasibleObjective_epigraph_iff X f g A b u₂ t₂ x₂ r₂).1 hp₂
  rcases hp₁' with ⟨hx₁_feasible, hx₁_epi⟩
  rcases hp₂' with ⟨hx₂_feasible, hx₂_epi⟩
  have hfeasible :
      α • x₁ + β • x₂ ∈
        value_function_feasible_set X g A b (α • u₁ + β • u₂) (α • t₁ + β • t₂) := by
    exact combo_mem_valueFunctionFeasibleSet X g A b hg_convex hX_convex hα hβ hαβ
      hx₁_feasible hx₂_feasible
  have hf_epigraph : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} :=
    (is_convex_function_iff_convex_real_epigraph f).mp hf_convex
  have hvalue :
      f (α • x₁ + β • x₂) ≤ ((α * r₁ + β * r₂ : ℝ) : EReal) := by
    have hx₁_mem : (x₁, r₁) ∈ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} := hx₁_epi
    have hx₂_mem : (x₂, r₂) ∈ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} := hx₂_epi
    simpa [Prod.smul_mk, Prod.mk_add_mk] using
      (convex_iff_add_mem.mp hf_epigraph) hx₁_mem hx₂_mem hα hβ hαβ
  have hcombo :
      jointFeasibleObjective X f g A b
          (((α • u₁ + β • u₂, α • t₁ + β • t₂), α • x₁ + β • x₂))
        ≤ ((α * r₁ + β * r₂ : ℝ) : EReal) := by
    exact (mem_jointFeasibleObjective_epigraph_iff X f g A b
      (α • u₁ + β • u₂) (α • t₁ + β • t₂) (α • x₁ + β • x₂)
      (α * r₁ + β * r₂)).2 ⟨hfeasible, hvalue⟩
  simpa [Prod.smul_mk, Prod.mk_add_mk] using hcombo

/-- The perturbation value function is the partial infimum of the joint constrained objective
over the primal variable. -/
@[simp] theorem valueFunction_eq_partialInf_jointFeasibleObjective
    (X : Set E) (f : E → EReal) (g : Fin m → E → EReal)
    (A : E →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin p))
    (u : EuclideanSpace ℝ (Fin m)) (t : EuclideanSpace ℝ (Fin p)) :
    value_function X f g A b (u, t) =
      sInf (Set.range fun x : E ↦ jointFeasibleObjective X f g A b ((u, t), x)) := by
  classical
  rw [value_function_apply]
  apply le_antisymm
  ·
    refine le_sInf ?_
    intro y hy
    rcases hy with ⟨x, rfl⟩
    by_cases hx : x ∈ value_function_feasible_set X g A b u t
    · simpa [jointFeasibleObjective, hx] using
        (sInf_le (by exact ⟨x, hx, rfl⟩) :
          sInf (f '' value_function_feasible_set X g A b u t) ≤ f x)
    · simp [jointFeasibleObjective, hx]
  ·
    refine le_sInf ?_
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    simpa [jointFeasibleObjective, hx] using
      (sInf_le (Set.mem_range_self x) :
        sInf (Set.range fun x : E ↦ jointFeasibleObjective X f g A b ((u, t), x)) ≤
          jointFeasibleObjective X f g A b ((u, t), x))

/-- The perturbation value function is convex when the objective, inequality constraints,
and base constraint set are convex. -/
theorem value_function_is_convex (X : Set E) (f : E → EReal) (g : Fin m → E → EReal)
    (A : E →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin p))
    (hf_convex : is_convex_function f) (hg_convex : ∀ i : Fin m, is_convex_function (g i))
    (hX_convex : Convex ℝ X) :
    is_convex_function (value_function X f g A b) := by
  have hJointConvex :
      is_convex_function (jointFeasibleObjective X f g A b) :=
    jointFeasibleObjective_isConvex X f g A b hf_convex hg_convex hX_convex
  have hPartial :
      is_convex_function
        (fun z : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p)) ↦
          sInf (Set.range fun x : E ↦ jointFeasibleObjective X f g A b (z, x))) :=
    partial_infimum_is_convex_function hJointConvex
  have hPartialEq :
      (fun z : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p)) ↦
        sInf (Set.range fun x : E ↦ jointFeasibleObjective X f g A b (z, x))) =
        value_function X f g A b := by
    funext z
    rcases z with ⟨u, t⟩
    symm
    exact valueFunction_eq_partialInf_jointFeasibleObjective X f g A b u t
  simpa [hPartialEq] using hPartial

end
