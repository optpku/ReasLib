/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Util.Notation3
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Additive updates of a single coordinate

For a point `x` in a dependent product, `block_coordinate_update x i d` adds
`d` to the `i`-th coordinate and retains all other coordinates. Successive
updates at the same coordinate add their displacements. In an additive
commutative group, the displacement `y - x i` replaces that coordinate by `y`.

At a fixed point and coordinate, taking a real affine combination of updated
points combines their displacements with the same coefficients. For a finite
product of copies of an additive commutative monoid, the coordinate sum changes
by the inserted displacement.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

universe u v

section

variable {ι : Type u} {Ei : ι → Type v}
variable [∀ i, AddZeroClass (Ei i)]

scoped[BlockUpdate] notation "𝒰[" i "]" =>
  @Pi.single _ _ _ (Classical.decEq _) i

/-- Updating only the `i`-th block of `x` by the displacement `d`, equivalently `x + Pi.single i d`. -/
def block_coordinate_update
    (x : (i : ι) → Ei i) (i : ι) (d : Ei i) : (i : ι) → Ei i :=
  x + @Pi.single ι Ei (fun _ ↦ inferInstance) (Classical.decEq ι) i d

-- Proof sketch: in the updated block we add the inserted displacement `d` to `x i`.
/-- The `i`-th coordinate of the one-block update is `x i + d`. -/
@[simp] theorem block_coordinate_update_apply_same
    (x : (i : ι) → Ei i) (i : ι) (d : Ei i) :
    block_coordinate_update x i d i = x i + d := by
  -- At the updated coordinate, `Pi.single` contributes exactly the inserted displacement.
  classical
  simp [block_coordinate_update]

-- Proof sketch: away from the updated block the inserted displacement vanishes.
/-- Away from the updated block, `block_coordinate_update` agrees with the original point. -/
@[simp] theorem block_coordinate_update_apply_ne
    (x : (i : ι) → Ei i) {i j : ι} (d : Ei i) (hji : j ≠ i) :
    block_coordinate_update x i d j = x j := by
  -- Away from the chosen block, `Pi.single` vanishes.
  classical
  simp [block_coordinate_update, hji]

-- Proof sketch: compare `block_coordinate_update x i d` and `Function.update x i (x i + d)`
-- coordinatewise; both agree with `x i + d` at the active block and with `x` elsewhere.
/-- Updating block `i` by the displacement `d` is the same as `Function.update` at the new block
value `x i + d`. -/
theorem block_coordinate_update_eq_update
    [DecidableEq ι]
    (x : (i : ι) → Ei i) (i : ι) (d : Ei i) :
    block_coordinate_update x i d =
      Function.update x i (x i + d) := by
  ext j
  by_cases hj : j = i
  · subst j
    simp [block_coordinate_update]
  · simp [block_coordinate_update, Function.update, hj]


/-- A zero displacement in any block leaves the point unchanged. -/
@[simp] theorem block_coordinate_update_zero
    (x : (i : ι) → Ei i) (i : ι) :
    block_coordinate_update x i 0 = x := by
  funext j
  by_cases hji : j = i
  · subst j
    simp
  · exact block_coordinate_update_apply_ne x 0 hji

end

section

variable {ι : Type u} {Ei : ι → Type v}
variable [∀ i, AddMonoid (Ei i)]

/-- Two successive updates in the same block add their displacements in order. -/
theorem block_coordinate_update_add
    {i : ι} (x : (j : ι) → Ei j) (d e : Ei i) :
    block_coordinate_update (block_coordinate_update x i d) i e =
      block_coordinate_update x i (d + e) := by
  funext j
  by_cases hji : j = i
  · subst j
    simp [add_assoc]
  · simp [block_coordinate_update_apply_ne, hji]

end

section

variable {ι : Type u} {Ei : ι → Type v}
variable [∀ i, AddCommGroup (Ei i)]

/-- Displacing block `i` by the residual to `yi` makes its updated value equal to `yi`. -/
@[simp] theorem block_coordinate_update_apply_target
    (x : (i : ι) → Ei i) (i : ι) (yi : Ei i) :
    block_coordinate_update x i (yi - x i) i = yi := by
  rw [block_coordinate_update_apply_same, add_comm, sub_add_cancel]

/-- Displacing block `i` by the residual to `yi` is direct replacement by `yi`. -/
theorem block_coordinate_update_eq_update_target
    [DecidableEq ι] (x : (i : ι) → Ei i) (i : ι) (yi : Ei i) :
    block_coordinate_update x i (yi - x i) = Function.update x i yi := by
  rw [block_coordinate_update_eq_update, add_comm, sub_add_cancel]

/-- Following a displacement `d` by the residual `e - d` yields the displacement `e`
from the original point. -/
theorem block_coordinate_update_sub
    {i : ι} (x : (j : ι) → Ei j) (d e : Ei i) :
    block_coordinate_update (block_coordinate_update x i d) i (e - d) =
      block_coordinate_update x i e := by
  rw [block_coordinate_update_add, add_comm d, sub_add_cancel]

/-- At a fixed base point and block, affine combinations of updated points agree with
updating by the affine combination of their displacements. -/
theorem block_coordinate_update_affine_combination
    [∀ i, Module ℝ (Ei i)]
    {i : ι} (x : (j : ι) → Ei j) (d e : Ei i)
    {a b : ℝ} (hab : a + b = 1) :
    a • block_coordinate_update x i d + b • block_coordinate_update x i e =
      block_coordinate_update x i (a • d + b • e) := by
  funext j
  simp only [Pi.add_apply, Pi.smul_apply]
  by_cases hji : j = i
  · subst j
    calc
      _ = (a • x i + b • x i) + (a • d + b • e) := by
        simp only [block_coordinate_update_apply_same, smul_add, add_add_add_comm]
      _ = _ := by
        rw [← add_smul, hab, one_smul, block_coordinate_update_apply_same]
  · simp only [block_coordinate_update_apply_ne _ _ hji, ← add_smul, hab, one_smul]

end

/-- Summing a single-coordinate additive update increases the total by the displacement. -/
theorem sum_block_coordinate_update
    {ι A : Type*} [Fintype ι] [AddCommMonoid A] (w : ι → A) (i : ι) (d : A) :
    (∑ j, block_coordinate_update w i d j) = (∑ j, w j) + d := by
  classical
  simp [block_coordinate_update, Finset.sum_add_distrib]
