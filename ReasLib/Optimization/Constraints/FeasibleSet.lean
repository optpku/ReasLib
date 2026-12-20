/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang, Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Filter.Extr
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Tactic.FunProp
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Geometry.Manifold.Instances.Real
public import ReasLib.Analysis.Convex.StandardSimplex

/-!
# Feasible sets for constrained optimization

This module treats weak and strict inequality feasible sets and expresses Slater's condition
as existence of a strictly feasible point. For finitely many continuous constraints, the
strict feasible set lies in the interior, and a frontier point has a tight constraint.
The module also treats linear equality slices, row-defined polyhedra, and feasible sets for
simplex and dual optimization. Its feasible-ray lemma combines affine constraints with
strict inequalities that persist locally by continuity.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapters 3, 8, and 12.
* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapters 1 and 3.
* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 1.
-/

@[expose] public section

universe u v

section

variable {E : Type u} {ι : Type v}

/-- The feasible set of the inequality-constrained problem cut out by the family `g`. -/
def inequality_feasible_set (g : ι → E → ℝ) : Set E :=
  {x | ∀ i, g i x ≤ 0}

variable {g : ι → E → ℝ}

/-- Membership in `inequality_feasible_set g` means satisfying every inequality constraint
`g i x ≤ 0`. -/
@[simp] theorem mem_inequality_feasible_set {x : E} :
    x ∈ inequality_feasible_set g ↔ ∀ i, g i x ≤ 0 :=
  Iff.rfl

/-- The strict feasible set consists of points satisfying every inequality strictly. -/
def strict_inequality_feasible_set (g : ι → E → ℝ) : Set E :=
  {x | ∀ i, g i x < 0}

/-- Membership in the strict feasible set is pointwise strict feasibility. -/
@[simp] theorem mem_strict_inequality_feasible_set {x : E} :
    x ∈ strict_inequality_feasible_set g ↔ ∀ i, g i x < 0 :=
  Iff.rfl

/-- Every strictly feasible point is feasible for the corresponding non-strict constraints. -/
theorem strict_inequality_feasible_set_subset_inequality_feasible_set :
    strict_inequality_feasible_set g ⊆ inequality_feasible_set g := fun _ hx i ↦
  le_of_lt (hx i)

end

section

variable {E : Type u} {m : ℕ}

/-- Slater's condition asserts nonemptiness of the strict feasible set. -/
def slaters_condition (g : Fin m → E → ℝ) : Prop :=
  (strict_inequality_feasible_set g).Nonempty

/-- Slater's condition is equivalent to existence of a point satisfying all constraints strictly. -/
@[simp] theorem slaters_condition_iff (g : Fin m → E → ℝ) :
    slaters_condition g ↔ ∃ x : E, ∀ i : Fin m, g i x < 0 :=
  Iff.rfl

end

section

open Set

variable {α : Type u} [TopologicalSpace α] {ι : Type v}

/-- The feasible set cut out by continuous nonstrict inequalities is closed. -/
theorem isClosed_inequality_feasible_set (f : ι → C(α, ℝ)) :
    IsClosed (inequality_feasible_set (fun j x ↦ f j x)) := by
  simpa [inequality_feasible_set, ofPred_forall] using
    isClosed_iInter fun j ↦ isClosed_le (f j).continuous continuous_const

variable [Finite ι]

/-- Every point satisfying all constraints strictly lies in the interior of the feasible set. -/
theorem strict_inequality_feasible_set_subset_interior
    (f : ι → C(α, ℝ)) :
    strict_inequality_feasible_set (fun j x ↦ f j x) ⊆
      interior (inequality_feasible_set (fun j x ↦ f j x)) :=
  (by
    simpa [strict_inequality_feasible_set, ofPred_forall] using
      (isOpen_iInter_of_finite fun j ↦ isOpen_lt (f j).continuous continuous_const) :
    IsOpen (strict_inequality_feasible_set (fun j x ↦ f j x))).subset_interior_iff.mpr
      strict_inequality_feasible_set_subset_inequality_feasible_set

/-- If every interior point of the feasible set satisfies the continuous constraints strictly,
then the strict feasible set equals the interior. -/
theorem strict_inequality_feasible_set_eq_interior
    (f : ι → C(α, ℝ))
    (hinterior : interior (inequality_feasible_set (fun j x ↦ f j x)) ⊆
      strict_inequality_feasible_set (fun j x ↦ f j x)) :
    strict_inequality_feasible_set (fun j x ↦ f j x) =
      interior (inequality_feasible_set (fun j x ↦ f j x)) :=
  subset_antisymm
    (strict_inequality_feasible_set_subset_interior f)
    hinterior

/-- On the frontier of the feasible set of a finite continuous constraint family,
some constraint has value zero. -/
theorem exists_eq_zero_of_mem_frontier_inequality_feasible_set
    (f : ι → C(α, ℝ)) {x : α}
    (hx : x ∈ frontier (inequality_feasible_set (fun j x ↦ f j x))) :
    ∃ j : ι, f j x = 0 := by
  have hx' : x ∈ inequality_feasible_set (fun j x ↦ f j x) \
      interior (inequality_feasible_set (fun j x ↦ f j x)) := by
    simpa [(isClosed_inequality_feasible_set f).frontier_eq] using hx
  have hxle : ∀ j : ι, f j x ≤ 0 := hx'.1
  have hxnotstrict : x ∉ strict_inequality_feasible_set (fun j x ↦ f j x) := by
    intro hxstrict
    exact hx'.2 (strict_inequality_feasible_set_subset_interior f hxstrict)
  change ¬ (∀ j : ι, f j x < 0) at hxnotstrict
  obtain ⟨j, hj⟩ := not_forall.mp hxnotstrict
  exact ⟨j, le_antisymm (hxle j) (le_of_not_gt hj)⟩

end

noncomputable section

variable {E : Type u} {Λ : Type v} [AddCommMonoid E] [Module ℝ E]
  [AddCommMonoid Λ] [Module ℝ Λ]

/-- The feasible set cut out by the ambient constraint `x ∈ Q` and the linear equality
constraint `A x = b`. -/
def linearEqualityFeasibleSet (Q : Set E) (A : E →ₗ[ℝ] Λ) (b : Λ) : Set E :=
  {x | x ∈ Q ∧ A x = b}

/-- Membership in `linearEqualityFeasibleSet Q A b` is exactly ambient feasibility together with
the equality constraint `A x = b`. -/
@[simp] theorem mem_linearEqualityFeasibleSet_iff
    {Q : Set E} {A : E →ₗ[ℝ] Λ} {b : Λ} {x : E} :
    x ∈ linearEqualityFeasibleSet Q A b ↔ x ∈ Q ∧ A x = b :=
  Iff.rfl

end

noncomputable section

variable {n p : ℕ}

/-- The polyhedral feasible set consists of the Euclidean vectors satisfying the matrix
inequality `A x ≤ b`. -/
def polyhedral_projection_feasible_set
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  inequality_feasible_set (fun i x ↦ A.toEuclideanLin x i - b i)

/-- Membership in the polyhedral feasible set means satisfying every row inequality
`A x ≤ b`. -/
@[simp] theorem mem_polyhedral_projection_feasible_set
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p))
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ polyhedral_projection_feasible_set A b ↔
      ∀ i : Fin p, A.toEuclideanLin x i ≤ b i := by
  constructor
  · intro hx i
    exact sub_nonpos.mp (show A.toEuclideanLin x i - b i ≤ 0 from hx i)
  · intro hx i
    exact sub_nonpos.mpr (hx i)

/-- The polyhedral feasible set is exactly the set of Euclidean vectors satisfying every row
inequality `A x ≤ b`. -/
theorem polyhedral_projection_feasible_set_eq_setOf
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p)) :
    polyhedral_projection_feasible_set A b =
      {x | ∀ i : Fin p, A.toEuclideanLin x i ≤ b i} := by
  -- Extensionality reduces the set equality to the rowwise membership characterization.
  ext x
  simp [mem_polyhedral_projection_feasible_set]

/-- The feasible set of a real matrix equality with coordinatewise nonnegativity
constraints is convex. -/
theorem Matrix.convex_eq_and_nonneg {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin n) | A.toEuclideanLin x = b ∧ ∀ i : Fin n, 0 ≤ x i} := by
  have hFiber :
      Convex ℝ (A.toEuclideanLin ⁻¹' ({b} : Set (EuclideanSpace ℝ (Fin m)))) :=
    (convex_singleton b).linear_preimage A.toEuclideanLin
  have hOrthant : Convex ℝ {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, 0 ≤ x i} :=
    EuclideanQuadrant.convex
  convert hFiber.inter hOrthant using 1
  ext x
  simp [Set.preimage]

end

section

variable {E : Type u}

/-- The feasible set is the intersection of an ambient set with the set satisfying every
nonpositive inequality constraint. -/
def dual_projected_subgradient_feasible_set {m : ℕ}
    (X : Set E) (g : Fin m → E → ℝ) : Set E :=
  X ∩ inequality_feasible_set g

/-- Membership in the feasible set means belonging to the ambient set and satisfying every
inequality constraint. -/
@[simp] theorem mem_dual_projected_subgradient_feasible_set {m : ℕ}
    {X : Set E} {g : Fin m → E → ℝ} {x : E} :
    x ∈ dual_projected_subgradient_feasible_set X g ↔ x ∈ X ∧ ∀ i : Fin m, g i x ≤ 0 := by
  rfl

/-- A point of the ambient set at which every constraint vanishes belongs to the
inequality-constrained feasible set. -/
lemma constraint_eq_zero_mem_dual_projected_subgradient_feasible_set
    {m : ℕ} {X : Set E} {g : Fin m → E → ℝ} {xBar : E}
    (hxBar : xBar ∈ X) (hzero : ∀ i : Fin m, g i xBar = 0) :
    xBar ∈ dual_projected_subgradient_feasible_set X g := by
  -- Rewriting feasible-set membership reduces feasibility to the ambient membership and the
  -- coordinatewise inequalities.
  rw [mem_dual_projected_subgradient_feasible_set]
  refine ⟨hxBar, ?_⟩
  intro i
  simp [hzero i]

variable {α : Type v} [Preorder α]

/-- A point is feasible and minimizes an objective on the inequality-constrained feasible set
exactly when it belongs to the ambient set, satisfies every inequality constraint, and has no
larger objective value than any point satisfying those same conditions. -/
theorem isMinOn_dual_projected_subgradient_feasible_set_iff
    {m : ℕ} {f : E → α} {X : Set E} {g : Fin m → E → ℝ} {x : E} :
    x ∈ dual_projected_subgradient_feasible_set X g ∧
      IsMinOn f (dual_projected_subgradient_feasible_set X g) x ↔
      x ∈ X ∧
        (∀ i : Fin m, g i x ≤ 0) ∧
        ∀ y, y ∈ X → (∀ i : Fin m, g i y ≤ 0) → f x ≤ f y := by
  constructor
  · rintro ⟨hx, hmin⟩
    rcases (mem_dual_projected_subgradient_feasible_set.mp hx) with ⟨hxX, hxg⟩
    rw [isMinOn_iff] at hmin
    refine ⟨hxX, hxg, ?_⟩
    intro y hyX hyg
    exact hmin y <| mem_dual_projected_subgradient_feasible_set.mpr ⟨hyX, hyg⟩
  · rintro ⟨hxX, hxg, hmin⟩
    refine ⟨mem_dual_projected_subgradient_feasible_set.mpr ⟨hxX, hxg⟩, ?_⟩
    rw [isMinOn_iff]
    intro y hy
    rcases (mem_dual_projected_subgradient_feasible_set.mp hy) with ⟨hyX, hyg⟩
    exact hmin y hyX hyg

end

section

open Matrix

variable {m n : ℕ}

/-- The feasible set of a linear program on the standard simplex consists of the vectors
satisfying the coordinatewise linear inequality `A *ᵥ x ≤ b`. -/
def simplex_linear_program_feasible_set
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) : Set (Fin n → ℝ) :=
  {x | A *ᵥ x ≤ b ∧ x ∈ standardSimplex ℝ (Fin n)}

/-- Membership in the simplex-constrained feasible set means satisfying the matrix inequality
and belonging to the standard simplex. -/
@[simp] theorem mem_simplex_linear_program_feasible_set
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {x : Fin n → ℝ} :
    x ∈ simplex_linear_program_feasible_set A b ↔
      A *ᵥ x ≤ b ∧ x ∈ standardSimplex ℝ (Fin n) := by
  rfl

/-- A vector is feasible and minimizes the linear objective on the simplex-constrained feasible
set exactly when it satisfies both constraints and has no larger objective value than every
vector satisfying those constraints. -/
theorem isMinOn_simplex_linear_program_feasible_set_iff
    {c : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {x : Fin n → ℝ} :
    x ∈ simplex_linear_program_feasible_set A b ∧
      IsMinOn (fun y ↦ c ⬝ᵥ y) (simplex_linear_program_feasible_set A b) x ↔
      A *ᵥ x ≤ b ∧
        x ∈ standardSimplex ℝ (Fin n) ∧
        ∀ y, A *ᵥ y ≤ b → y ∈ standardSimplex ℝ (Fin n) → c ⬝ᵥ x ≤ c ⬝ᵥ y := by
  rw [isMinOn_iff]
  simp [mem_simplex_linear_program_feasible_set, and_assoc]

end

@[expose] public section

section AffineFeasibleRay

open Set Filter
open scoped Topology

/-- A finite family of continuous strict inequalities stays positive along a sufficiently short ray.
The affine equalities and active inequalities need no continuity assumptions. -/
theorem exists_pos_forall_mem_feasible_ray
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι κ η : Type*} [Finite η] {s : Set E} {x v : E}
    (a : ι → E →ᵃ[ℝ] ℝ) (c : κ → E →ᵃ[ℝ] ℝ) (g : η → E → ℝ)
    (hs : s ∈ 𝓝 x)
    (he : ∀ i, a i x = 0) (hev : ∀ i, (a i).linear v = 0)
    (ha : ∀ j, c j x = 0) (hav : ∀ j, 0 ≤ (c j).linear v)
    (hg : ∀ j, ContinuousAt (g j) x) (hpos : ∀ j, 0 < g j x) :
    ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) δ,
      x + t • v ∈ s ∧ (∀ i, a i (x + t • v) = 0) ∧
        (∀ j, 0 ≤ c j (x + t • v)) ∧ ∀ j, 0 < g j (x + t • v) := by
  have hray : ContinuousAt (fun t : ℝ ↦ x + t • v) 0 := by fun_prop
  have hdom : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ s := by
    exact hray.tendsto (by simpa using hs)
  have hstrict : ∀ᶠ t : ℝ in 𝓝 0, ∀ j, 0 < g j (x + t • v) := by
    rw [Filter.eventually_all]
    intro j
    have ht : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 0) (𝓝 x) := by
      simpa using hray.tendsto
    exact ((hg j).tendsto.comp ht).eventually_const_lt (hpos j)
  obtain ⟨δ, hδ, hsegment⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (show {t : ℝ | x + t • v ∈ s ∧ ∀ j, 0 < g j (x + t • v)} ∈ 𝓝[≥] 0 from
      mem_nhdsWithin_of_mem_nhds (hdom.and hstrict))
  have hformula (f : E →ᵃ[ℝ] ℝ) (t : ℝ) :
      f (x + t • v) = t * f.linear v + f x := by
    calc
      f (x + t • v) = f (t • v +ᵥ x) := by simp only [vadd_eq_add, add_comm]
      _ = f.linear (t • v) + f x := f.map_vadd x (t • v)
      _ = t * f.linear v + f x := by rw [map_smul, smul_eq_mul]
  refine ⟨δ, hδ, ?_⟩
  intro t ht
  obtain ⟨hts, htg⟩ := hsegment ht
  refine ⟨hts, ?_, ?_, htg⟩
  · intro i
    rw [hformula, hev i, he i, mul_zero, add_zero]
  · intro j
    rw [hformula, ha j, add_zero]
    exact mul_nonneg ht.1 (hav j)

end AffineFeasibleRay
