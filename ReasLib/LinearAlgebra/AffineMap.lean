/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen, Wanli Ma, Pengfei Hao, Chenyi Li, Siyuan Shao,
  Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
-/

module

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Linarith
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.LinearAlgebra.AffineSpace.Combination
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Affine maps on modules

A function between real modules is affine exactly when it preserves all two-point affine
combinations, or equivalently when subtracting its value at zero gives a linear map. For real
coordinate spaces this gives the representation as a linear map plus a translation, and
the inverse is affine when the linear part is invertible.

The module also gives formulas for preimages, displacements along affine lines, and weighted
sums, and shows that a real-valued affine map on a nonempty affine subspace extends to the
ambient space.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in
  Hilbert Spaces*, Chapter 1.
* R. Tyrrell Rockafellar, *Convex Analysis*, Section 1.
* Yurii Nesterov, *Lectures on Convex Optimization*, Chapter 7.
* Yurii Nesterov, *Smooth Minimization of Non-Smooth Functions*, Section 5.
-/

public section

/-- Membership in the preimage of a set under a linear map translated by `b` is exactly
the condition that the linear image plus `b` belongs to the set. -/
@[simp] theorem mem_preimage_linearMap_add_iff
    {R E F : Type*} [Ring R] [AddCommGroup E] [Module R E]
    [AddCommGroup F] [Module R F]
    {A : E →ₗ[R] F} {b : F} {Qx : Set F} {y : E} :
    y ∈ ((A.toAffineMap +ᵥ AffineMap.const R E b) ⁻¹' Qx) ↔
      A y + b ∈ Qx :=
  Iff.rfl

universe u v

variable {X : Type u} {Y : Type v} [AddCommGroup X] [Module ℝ X]
  [AddCommGroup Y] [Module ℝ Y]

private lemma centered_map_smul_of_affine_combination (T : X → Y)
    (hT : ∀ x y : X, ∀ t : ℝ, T ((1 - t) • x + t • y) = (1 - t) • T x + t • T y)
    (x : X) (μ : ℝ) :
    T (μ • x) - T 0 = μ • (T x - T 0) := by
  have hAffine : T (μ • x) = μ • T x + (1 - μ) • T 0 := by
    simpa using hT x 0 (1 - μ)
  have hShift : (1 - μ) • T 0 = -(μ • T 0) + T 0 := by
    rw [sub_eq_add_neg, add_smul, one_smul, neg_smul]
    abel
  rw [sub_eq_iff_eq_add]
  calc
    T (μ • x) = μ • T x + (1 - μ) • T 0 := hAffine
    _ = μ • T x + (-(μ • T 0) + T 0) := by rw [hShift]
    _ = μ • (T x - T 0) + T 0 := by
      rw [smul_sub, sub_eq_add_neg]
      abel

private lemma centered_map_half_sum_of_affine_combination (T : X → Y)
    (hT : ∀ x y : X, ∀ t : ℝ, T ((1 - t) • x + t • y) = (1 - t) • T x + t • T y)
    (x y : X) :
    T (((1 / 2 : ℝ) • x) + (1 / 2 : ℝ) • y) - T 0 =
      (1 / 2 : ℝ) • ((T x - T 0) + (T y - T 0)) := by
  have hMidpoint :
      T (((1 / 2 : ℝ) • x) + (1 / 2 : ℝ) • y) = (1 / 2 : ℝ) • T x + (1 / 2 : ℝ) • T y := by
    have h := hT x y (1 / 2 : ℝ)
    convert h using 1 <;> congr 1 <;> ring
  have hHalf : ((1 / 2 : ℝ) • T 0) + (1 / 2 : ℝ) • T 0 = T 0 := by
    rw [← add_smul, show (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 by ring, one_smul]
  calc
    T (((1 / 2 : ℝ) • x) + (1 / 2 : ℝ) • y) - T 0
        = ((1 / 2 : ℝ) • T x + (1 / 2 : ℝ) • T y) -
            (((1 / 2 : ℝ) • T 0) + (1 / 2 : ℝ) • T 0) := by
              rw [hMidpoint, hHalf]
    _ = (1 / 2 : ℝ) • ((T x - T 0) + (T y - T 0)) := by
      rw [smul_add, smul_sub, smul_sub]
      abel

private lemma centered_map_add_of_affine_combination (T : X → Y)
    (hT : ∀ x y : X, ∀ t : ℝ, T ((1 - t) • x + t • y) = (1 - t) • T x + t • T y)
    (x y : X) :
    T (x + y) - T 0 = (T x - T 0) + (T y - T 0) := by
  have hScale :=
    centered_map_smul_of_affine_combination T hT
      (((1 / 2 : ℝ) • x) + (1 / 2 : ℝ) • y) (2 : ℝ)
  have hx : (2 : ℝ) • ((1 / 2 : ℝ) • x) = x := by
    calc
      (2 : ℝ) • ((1 / 2 : ℝ) • x) = ((2 : ℝ) * (1 / 2 : ℝ)) • x := by
        simp
      _ = x := by norm_num
  have hy : (2 : ℝ) • ((1 / 2 : ℝ) • y) = y := by
    calc
      (2 : ℝ) • ((1 / 2 : ℝ) • y) = ((2 : ℝ) * (1 / 2 : ℝ)) • y := by
        simp
      _ = y := by norm_num
  have hArg : (2 : ℝ) • (((1 / 2 : ℝ) • x) + (1 / 2 : ℝ) • y) = x + y := by
    rw [smul_add, hx, hy]
  have hCentered :
      (2 : ℝ) • ((1 / 2 : ℝ) • ((T x - T 0) + (T y - T 0))) =
        (T x - T 0) + (T y - T 0) := by
    calc
      (2 : ℝ) • ((1 / 2 : ℝ) • ((T x - T 0) + (T y - T 0))) =
          ((2 : ℝ) * (1 / 2 : ℝ)) • ((T x - T 0) + (T y - T 0)) := by
            simp
      _ = (T x - T 0) + (T y - T 0) := by norm_num
  calc
    T (x + y) - T 0
        = T ((2 : ℝ) • (((1 / 2 : ℝ) • x) + (1 / 2 : ℝ) • y)) - T 0 := by rw [hArg]
    _ = (2 : ℝ) • (T (((1 / 2 : ℝ) • x) + (1 / 2 : ℝ) • y) - T 0) := hScale
    _ = (2 : ℝ) • ((1 / 2 : ℝ) • ((T x - T 0) + (T y - T 0))) := by
          rw [centered_map_half_sum_of_affine_combination T hT x y]
    _ = (T x - T 0) + (T y - T 0) := hCentered

/-- For real modules, preserving every affine combination is equivalent to being the
coercion of a bundled affine map. -/
theorem affine_combination_iff_exists_affineMap (T : X → Y) :
    (∀ x y : X, ∀ t : ℝ, T ((1 - t) • x + t • y) = (1 - t) • T x + t • T y) ↔
      ∃ A : X →ᵃ[ℝ] Y, (A : X → Y) = T := by
  constructor
  · intro hT
    let L : X →ₗ[ℝ] Y := IsLinearMap.mk' (fun x : X ↦ T x - T 0)
      { map_add := fun x y ↦ centered_map_add_of_affine_combination T hT x y
        map_smul := fun t x ↦ centered_map_smul_of_affine_combination T hT x t }
    refine ⟨AffineMap.mk' T L 0 ?_, rfl⟩
    intro x
    simp [L, sub_eq_add_neg, add_assoc]
  · rintro ⟨A, rfl⟩ x y t
    simpa [AffineMap.lineMap_apply_module] using A.apply_lineMap x y t

/-- For a map between real modules, existence of a bundled affine map is equivalent
to linearity of its translation by the value at the origin. -/
theorem affine_iff_isLinearMap_sub_apply_zero (T : X → Y) :
    (∃ A : X →ᵃ[ℝ] Y, (A : X → Y) = T) ↔
      IsLinearMap ℝ (fun x : X ↦ T x - T 0) := by
  constructor
  · rintro ⟨A, rfl⟩
    have hCentered : (fun x : X ↦ A x - A 0) = A.linear := by
      funext x
      simpa using (congrArg (fun f : X → Y ↦ f x) A.decomp').symm
    rw [hCentered]
    exact A.linear.isLinear
  · intro hL
    let L : X →ₗ[ℝ] Y := IsLinearMap.mk' (fun x : X ↦ T x - T 0) hL
    refine ⟨AffineMap.mk' T L 0 ?_, rfl⟩
    intro x
    simp [L, sub_eq_add_neg, add_assoc]

/-- The displacement between two points on an affine line is the endpoint difference
scaled by the difference of their real parameters. -/
theorem AffineMap.lineMap_sub_lineMap (x y : X) (s t : ℝ) :
    AffineMap.lineMap x y s - AffineMap.lineMap x y t = (s - t) • (y - x) := by
  simp only [AffineMap.lineMap_apply_module', sub_smul]
  abel

/-- For weights with nonzero sum, weighting the displacements from their affine interpolant
and evaluating a linear functional gives the second weight times the evaluation on `x - z`. -/
theorem LinearMap.weighted_sub_apply_lineMap (g : X →ₗ[ℝ] ℝ) (a b : ℝ)
    (hab : a + b ≠ 0) (x y z : X) :
    let m := AffineMap.lineMap y z (b / (a + b))
    a * g (y - m) + b * g (x - m) = b * g (x - z) := by
  intro m
  have hm : g m = b / (a + b) * (g z - g y) + g y := by
    simp only [m, AffineMap.lineMap_apply_module', map_add, map_smul, map_sub, smul_eq_mul]
  have hweight : (a + b) * (b / (a + b)) = b := by
    rw [mul_comm, div_mul_cancel₀ _ hab]
  simp only [map_sub, hm]
  calc
    _ = a * g y + b * g x - ((a + b) * (b / (a + b)) * (g z - g y) +
          (a + b) * g y) := by ring
    _ = _ := by rw [hweight]; ring

section

open scoped BigOperators

variable {ι : Type v} [Fintype ι]
variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- Evaluating a finite weighted sum of real-valued affine maps gives the corresponding weighted
sum of their pointwise values. -/
theorem AffineMap.sum_smul_apply
    (α : ι → ℝ) (ℓ : ι → E →ᵃ[ℝ] ℝ) (x : E) :
    (∑ i, α i • ℓ i) x = ∑ i, α i * ℓ i x := by
  classical
  let s : Finset ι := Finset.univ
  change (s.sum fun i ↦ α i • ℓ i) x = s.sum fun i ↦ α i * ℓ i x
  clear_value s
  induction s using Finset.induction_on with
  | empty =>
      simp
  | insert i s his ih =>
      simp [his, ih, smul_eq_mul]

end

/-- A real-valued affine map on a nonempty affine subspace extends to the ambient real module
by projecting along a complement of the direction and matching the value at a chosen point. -/
theorem AffineSubspace.exists_affineMap_extension
    {F : Type*} [AddCommGroup F] [Module ℝ F]
    (s : AffineSubspace ℝ F) [Nonempty s] (b : s →ᵃ[ℝ] ℝ) :
    ∃ a : F →ᵃ[ℝ] ℝ, ∀ x : s, a x = b x := by
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl s.direction
  obtain ⟨p0⟩ := ‹Nonempty s›
  let L : F →ₗ[ℝ] ℝ := b.linear.comp (s.direction.projectionOnto q hq)
  let c : ℝ := b p0 - L p0
  let a : F →ᵃ[ℝ] ℝ :=
    { toFun := fun x ↦ L x + c
      linear := L
      map_vadd' := by
        intro p v
        simp [c, map_add, add_assoc, add_left_comm, add_comm] }
  refine ⟨a, ?_⟩
  intro x
  have hproj_x : s.direction.projectionOnto q hq (x -ᵥ p0) = x -ᵥ p0 := by
    exact Submodule.projectionOnto_apply_left hq (x -ᵥ p0)
  have hproj_sub :
      (s.direction.projectionOnto q hq x : F) -
          s.direction.projectionOnto q hq p0 =
        (x : F) - p0 := by
    calc
      (s.direction.projectionOnto q hq x : F) -
          s.direction.projectionOnto q hq p0 =
        ↑((s.direction.projectionOnto q hq) ((x : F) - p0)) := by
          simp [LinearMap.map_sub]
      _ = ↑(x -ᵥ p0) := congrArg Subtype.val hproj_x
      _ = (x : F) - p0 := rfl
  have hproj_vsub :
      s.direction.projectionOnto q hq x -
          s.direction.projectionOnto q hq p0 =
        x -ᵥ p0 := by
    exact Subtype.ext hproj_sub
  change L x + c = b x
  dsimp [c]
  have hb : b x = b.linear (x -ᵥ p0) + b p0 := by
    change b x = b.linear (x -ᵥ p0) +ᵥ b p0
    rw [← b.map_vadd, vsub_vadd]
  have hlin :
      b.linear (s.direction.projectionOnto q hq x) -
          b.linear (s.direction.projectionOnto q hq p0) =
        b.linear (x -ᵥ p0) := by
    rw [← b.linear.map_sub]
    simpa using congrArg b.linear hproj_vsub
  have hLx : L x = b.linear (s.direction.projectionOnto q hq x) := by
    rfl
  have hLp0 : L p0 = b.linear (s.direction.projectionOnto q hq p0) := by
    rfl
  rw [hLx, hLp0]
  linarith [hb, hlin]

/-- An affine map between modules evaluates to its linear part plus its value at zero. -/
theorem AffineMap.apply_eq_linear_add_apply_zero
    {R V W : Type*} [Ring R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (f : V →ᵃ[R] W) (x : V) :
    f x = f.linear x + f 0 :=
  congrFun (AffineMap.decomp f) x

namespace ReasLib

/-- A map between real coordinate spaces is affine when it preserves two-point affine
combinations for every real scalar. -/
@[expose] def IsAffineTransformation (n m : Nat)
    (T : (Fin n → Real) → (Fin m → Real)) : Prop :=
  ∀ x y : Fin n → Real, ∀ r : Real,
    T ((1 - r) • x + r • y) = (1 - r) • T x + r • T y

/-- Any affine transformation has a linear part plus a constant vector. -/
private lemma exists_linearMap_add_of_isAffineTransformation (n m : Nat)
    (T : (Fin n → Real) → (Fin m → Real)) :
    IsAffineTransformation n m T →
      ∃ A : (Fin n → Real) →ₗ[Real] (Fin m → Real), ∃ a : Fin m → Real,
        ∀ x : Fin n → Real, T x = A x + a := by
  intro hT
  obtain ⟨f, rfl⟩ := (affine_combination_iff_exists_affineMap T).1 hT
  exact ⟨f.linear, f 0, f.apply_eq_linear_add_apply_zero⟩

/-- Any map of the form `x ↦ A x + a` is an affine transformation. -/
private lemma isAffineTransformation_linearMap_add (n m : Nat)
    (A : (Fin n → Real) →ₗ[Real] (Fin m → Real)) (a : Fin m → Real) :
    IsAffineTransformation n m (fun x => A x + a) := by
  exact (affine_combination_iff_exists_affineMap _).2
    ⟨A.toAffineMap +ᵥ AffineMap.const ℝ (Fin n → ℝ) a, rfl⟩

/-- A function between real coordinate spaces is affine if and only if it is pointwise
a linear map plus a constant vector. -/
theorem isAffineTransformation_iff_exists_linearMap_add (n m : Nat)
    (T : (Fin n → Real) → (Fin m → Real)) :
    IsAffineTransformation n m T ↔
      ∃ A : (Fin n → Real) →ₗ[Real] (Fin m → Real), ∃ a : Fin m → Real,
        ∀ x : Fin n → Real, T x = A x + a := by
  constructor
  · exact exists_linearMap_add_of_isAffineTransformation n m T
  · rintro ⟨A, a, hT⟩
    have hAff : IsAffineTransformation n m (fun x => A x + a) :=
      isAffineTransformation_linearMap_add n m A a
    have hT' : T = fun x => A x + a := by
      funext x
      exact hT x
    simpa [hT'] using hAff

/-- An affine transformation preserves sums of scalar multiples of points when the
coefficients over the full finite index type sum to one. -/
lemma IsAffineTransformation.map_affineCombination_univ {m n : Nat}
    (T : (Fin n → Real) → (Fin n → Real))
    (b : Fin (m + 1) → Fin n → Real) (coeffs : Fin (m + 1) → Real)
    (hT : IsAffineTransformation n n T)
    (hsum : Finset.sum Finset.univ (fun i => coeffs i) = 1) :
    T (Finset.sum Finset.univ (fun i => coeffs i • b i)) =
      Finset.sum Finset.univ (fun i => coeffs i • T (b i)) := by
  obtain ⟨f, rfl⟩ := (affine_combination_iff_exists_affineMap T).1 hT
  simpa only [Finset.affineCombination_eq_linear_combination _ _ _ hsum, Function.comp_apply]
    using Finset.map_affineCombination (s := Finset.univ) b coeffs hsum f

/-- Rewrite the inverse formula into linear-plus-constant form. -/
private lemma linearEquiv_symm_sub_eq_add (n : Nat)
    (A : (Fin n → Real) ≃ₗ[Real] (Fin n → Real)) (a : Fin n → Real) :
    (fun x => A.symm (x - a)) =
      (fun x => (A.symm : (Fin n → Real) →ₗ[Real] (Fin n → Real)) x + (-A.symm a)) := by
  funext x
  simp [sub_eq_add_neg]

/-- The inverse formula is affine as a linear map plus translation. -/
private lemma isAffineTransformation_linearEquiv_symm_add (n : Nat)
    (A : (Fin n → Real) ≃ₗ[Real] (Fin n → Real)) (a : Fin n → Real) :
    IsAffineTransformation n n
      (fun x => (A.symm : (Fin n → Real) →ₗ[Real] (Fin n → Real)) x + (-A.symm a)) := by
  simpa using
    (isAffineTransformation_linearMap_add n n
      (A.symm : (Fin n → Real) →ₗ[Real] (Fin n → Real)) (-A.symm a))

/-- The inverse of an affine map with linear part `A` is affine. -/
theorem isAffineTransformation_inverse_linearEquiv_add (n : Nat)
    (A : (Fin n → Real) ≃ₗ[Real] (Fin n → Real)) (a : Fin n → Real) :
    IsAffineTransformation n n (fun x => A x + a) →
      IsAffineTransformation n n (fun x => A.symm (x - a)) := by
  intro _
  rw [linearEquiv_symm_sub_eq_add n A a]
  exact isAffineTransformation_linearEquiv_symm_add n A a

end ReasLib
