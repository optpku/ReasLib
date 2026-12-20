/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.AlternatingMinimization.Scheme
public import ReasLib.Order.Minimizer
public import Mathlib.Data.EReal.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Logic.Function.Basic

/-!
# Coordinatewise minima

A coordinatewise minimum lies in the effective domain of an extended-real
objective and minimizes every slice obtained by varying a single block.
In particular, replacing any one block cannot lower the objective value.

In the product space with the `PiLp 2` norm, the same condition gives a
minimum along every additive perturbation supported on a single block.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 14.
-/

@[expose] public section

universe v

section

variable {p : ℕ} {Ei : Fin p → Type v}

/-- A point is coordinate-wise minimal when it lies in the effective domain and each coordinate
minimizes the fixed-base block objective obtained by varying only that coordinate. -/
@[mk_iff is_coordinatewise_minimum_iff]
class is_coordinatewise_minimum
    (F : ((i : Fin p) → Ei i) → EReal) (xStar : (i : Fin p) → Ei i) : Prop where
  /-- A coordinate-wise minimum lies in the effective domain of the objective. -/
  mem_effective_domain : xStar ∈ effective_domain F
  /-- Each coordinate globally minimizes the fixed-base one-block objective. -/
  isMinOn (i : Fin p) :
    IsMinOn (alternating_minimization_block_objective F xStar xStar i) Set.univ (xStar i)

attribute [simp] is_coordinatewise_minimum.mem_effective_domain
attribute [simp] is_coordinatewise_minimum_iff

@[simp] theorem alternating_minimization_block_objective_base_self
    (F : ((i : Fin p) → Ei i) → EReal) (x : (i : Fin p) → Ei i) (i : Fin p) :
    alternating_minimization_block_objective F x x i (x i) = F x := by
  simp

/-- A coordinate-wise minimum supplies effective-domain membership through an explicit theorem. -/
theorem instEffectiveDomainOfIsCoordinatewiseMinimum
    {F : ((i : Fin p) → Ei i) → EReal} {xStar : (i : Fin p) → Ei i}
    [h : is_coordinatewise_minimum F xStar] :
    xStar ∈ effective_domain F :=
  h.mem_effective_domain

/-- At a coordinate-wise minimum, every one-coordinate replacement has objective value at least
`F xStar`. -/
theorem is_coordinatewise_minimum.le_update
    {F : ((i : Fin p) → Ei i) → EReal} {xStar : (i : Fin p) → Ei i}
    (h : is_coordinatewise_minimum F xStar) (i : Fin p) (y : Ei i) :
    F xStar ≤ F (Function.update xStar i y) := by
  simpa [alternating_minimization_block_objective_base_apply] using
    (isMinOn_iff.mp (h.isMinOn i)) y (by simp)

end

section

variable {p : ℕ} {Ei : Fin p → Type v}
variable [∀ i, NormedAddCommGroup (Ei i)]

@[simp] theorem add_single_zero
    (x : PiLp (2 : ENNReal) Ei) (i : Fin p) :
    x + PiLp.single (2 : ENNReal) i (0 : Ei i) = x := by
  ext j
  by_cases h : j = i
  · subst h
    simp [PiLp.single_eq_same]
  · simp [h, PiLp.single_eq_of_ne]

/-- In `PiLp 2 Ei`, the fixed-base block objective agrees with the additive singleton perturbation
of the ambient point. -/
@[simp] theorem alternating_minimization_block_objective_toLp_eq_add_single
    (F : PiLp (2 : ENNReal) Ei → EReal) (x : (i : Fin p) → Ei i) (i : Fin p) (y : Ei i) :
    alternating_minimization_block_objective (fun z ↦ F (WithLp.toLp 2 z)) x x i y =
      F (WithLp.toLp 2 x + PiLp.single (2 : ENNReal) i (y - x i)) := by
  rw [alternating_minimization_block_objective_base_apply]
  congr 1
  ext j
  by_cases h : j = i
  · subst h
    simp [PiLp.single_eq_same]
  · simp [Function.update, h, PiLp.single_eq_of_ne]

/-- A coordinate-wise minimum of a `PiLp` pullback induces an `IsMinOn` statement for additive
singleton perturbations. -/
theorem is_coordinatewise_minimum.isMinOn_add_single
    {F : PiLp (2 : ENNReal) Ei → EReal} {xStar : (i : Fin p) → Ei i}
    (h : is_coordinatewise_minimum (fun z ↦ F (WithLp.toLp 2 z)) xStar) (i : Fin p) :
    IsMinOn (fun y : Ei i ↦ F (WithLp.toLp 2 xStar + PiLp.single (2 : ENNReal) i y)) Set.univ 0 := by
  rw [isMinOn_iff]
  intro y hy
  have hi := (isMinOn_iff.mp (h.isMinOn i)) (xStar i + y) (by simp)
  have hi' :
      F (WithLp.toLp 2 xStar) ≤
        F (WithLp.toLp 2 (Function.update xStar i (xStar i + y))) := by
    simpa [alternating_minimization_block_objective_base_apply] using hi
  have hupdate :
      WithLp.toLp 2 (Function.update xStar i (xStar i + y)) =
        WithLp.toLp 2 xStar + PiLp.single (2 : ENNReal) i y := by
    ext j
    by_cases hji : j = i
    · subst hji
      simp [PiLp.single_eq_same]
    · simp [Function.update, hji, PiLp.single_eq_of_ne]
  simpa [hupdate] using hi'

/-- A coordinate-wise minimum of a `PiLp` pullback bounds every additive singleton perturbation. -/
theorem is_coordinatewise_minimum.le_add_single
    {F : PiLp (2 : ENNReal) Ei → EReal} {xStar : (i : Fin p) → Ei i}
    (h : is_coordinatewise_minimum (fun z ↦ F (WithLp.toLp 2 z)) xStar)
    (i : Fin p) (y : Ei i) :
    F (WithLp.toLp 2 xStar) ≤ F (WithLp.toLp 2 xStar + PiLp.single (2 : ENNReal) i y) := by
  have hy := (isMinOn_iff.mp (h.isMinOn_add_single i)) y (by simp)
  simpa using hy

end
