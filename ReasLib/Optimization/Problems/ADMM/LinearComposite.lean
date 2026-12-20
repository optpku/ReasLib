/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Problems.ADMM
public import Mathlib.Data.Set.Prod

/-!
# Linear-composite objectives in ADMM form

Introducing a second variable `z = A x` preserves the attainable values of
`f₁ x + f₂ (A x)`, so the infimum agrees with the infimum of the two-block
objective over the graph of `A`. For linear `A` the graph is the ADMM
feasible set with second block map `-id` and zero right-hand side.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 15.
-/

@[expose] public section

open Set

noncomputable section

universe u v

section

variable {X : Type u} {Z : Type v}

-- Proof sketch: identify the graph-feasible set with `univ.graphOn A`; every feasible pair has
-- the form `(x, A x)`, and on that graph `admm_objective f₁ f₂` agrees with the linear-composite
-- objective, so the two sets of attainable values have the same infimum.
/-- For arbitrary extended-real objectives and a map `A`, the infimum of
`x ↦ f₁ x + f₂ (A x)` equals the infimum of the two-block objective over the graph `A x = z`. -/
theorem admm_linear_composite_primal_infimum_eq_split_infimum
    (f₁ : X → EReal) (f₂ : Z → EReal) (A : X → Z) :
    sInf (Set.range (f₁ + (f₂ ∘ A))) =
      sInf (Set.image (admm_objective f₁ f₂) (univ.graphOn A)) := by
  have himage :
      Set.image (admm_objective f₁ f₂) (univ.graphOn A) =
        Set.range (f₁ + (f₂ ∘ A)) := by
    ext r
    constructor
    · rintro ⟨⟨x, z⟩, hxz, rfl⟩
      have hz : A x = z := by
        simpa using hxz
      subst z
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      refine ⟨(x, A x), ?_, ?_⟩
      · simp
      · rfl
  exact congrArg sInf himage.symm

end

section

variable {X : Type u} {Z : Type v}
variable {𝕜 : Type*} [Semiring 𝕜]
variable [AddCommMonoid X] [Module 𝕜 X]
variable [AddCommGroup Z] [Module 𝕜 Z]

/-- Under the additive-group structure needed to write the ADMM affine constraint as
`A x + (-id) z = 0`, the split feasible set is exactly the specialized ADMM feasible set. -/
theorem graphOn_eq_admm_feasible_set
    (A : X →ₗ[𝕜] Z) :
    univ.graphOn A =
      admm_feasible_set A (-LinearMap.id : Z →ₗ[𝕜] Z) 0 := by
  ext xz
  rcases xz with ⟨x, z⟩
  constructor
  · intro hx
    have hAz : A x = z := by
      simpa using hx
    rw [mem_admm_feasible_set]
    simpa [sub_eq_add_neg] using sub_eq_zero.mpr hAz
  · intro hx
    rw [mem_admm_feasible_set] at hx
    have hAz : A x = z := by
      exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hx)
    simp [hAz]

-- Proof sketch: rewrite the feasible set as the specialized ADMM feasible set
-- `A x + (-id) z = 0`. The constrained problem objective contributes only the feasible values
-- `admm_objective f₁ f₂ (x, z)` plus the infeasible value `⊤`, and adding `⊤` to a set of objective values
-- does not change its infimum.
/-- For a linear map into an additive-group module, the infimum of the two-block objective
over its graph equals the ADMM primal value with `B = -id` and `c = 0`. -/
theorem admm_linear_composite_split_infimum_eq_admm_problem_value
    (f₁ : X → EReal) (f₂ : Z → EReal) (A : X →ₗ[𝕜] Z) :
    sInf (Set.image (admm_objective f₁ f₂) (univ.graphOn A)) =
      admm_problem_value f₁ f₂ A (-LinearMap.id : Z →ₗ[𝕜] Z) 0 := by
  rw [admm_problem_value_eq_sInf, ← graphOn_eq_admm_feasible_set A]
  apply le_antisymm
  · apply le_sInf
    rintro r ⟨xz, rfl⟩
    by_cases hxz : xz ∈ univ.graphOn A
    · exact sInf_le ⟨xz, hxz, by
        simpa using (constrained_problem_objective_of_mem (admm_objective f₁ f₂) hxz).symm⟩
    · simp [constrained_problem_objective_of_not_mem (admm_objective f₁ f₂) hxz]
  · apply le_sInf
    rintro r ⟨xz, hxz, rfl⟩
    exact sInf_le ⟨xz, by
      simpa using constrained_problem_objective_of_mem (admm_objective f₁ f₂) hxz⟩

/-- For a linear map into an additive-group module, the linear-composite primal infimum
equals the ADMM primal value specialized to the split constraint `A x - z = 0`. -/
theorem admm_linear_composite_primal_infimum_eq_admm_problem_value
    (f₁ : X → EReal) (f₂ : Z → EReal) (A : X →ₗ[𝕜] Z) :
    sInf (Set.range (f₁ + (f₂ ∘ A))) =
      admm_problem_value f₁ f₂ A (-LinearMap.id : Z →ₗ[𝕜] Z) 0 := by
  rw [← admm_linear_composite_split_infimum_eq_admm_problem_value]
  exact admm_linear_composite_primal_infimum_eq_split_infimum f₁ f₂ A

end
