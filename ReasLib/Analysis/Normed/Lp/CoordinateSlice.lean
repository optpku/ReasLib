/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Coordinate slices in finite ℓᵖ products

`PALM.blockSlice` restricts a function on a finite dependent `PiLp` product to one
block by freezing the complementary blocks. In a finite ℓ² direct sum,
`lp.coordinateSlice` replaces one entry of a base family. Its coordinate formulas
show that the resulting map of the active coordinate preserves affine combinations.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator
  Theory in Hilbert Spaces*, Chapter 9, for the ℓ² coordinate slice.
-/

public section

namespace PALM

universe u v

variable {q : ℕ} {p : ENNReal} {E : Fin (q + 1) → Type u} {β : Type v}

/-- Restrict a function on a finite dependent `PiLp` product to block `i`, fixing the
complementary blocks at `frozen`, indexed by `i.succAbove`. -/
@[expose] def blockSlice (coupling : PiLp p E → β) (i : Fin (q + 1))
    (frozen : (j : Fin q) → E (i.succAbove j)) : E i → β :=
  fun value ↦ coupling (WithLp.toLp p (i.insertNth value frozen))

/-- Evaluate the slice by inserting the active value into the tuple of frozen blocks and
applying the function to the resulting `PiLp` point. -/
theorem blockSlice_apply (coupling : PiLp p E → β) (i : Fin (q + 1))
    (frozen : (j : Fin q) → E (i.succAbove j)) (value : E i) :
    blockSlice coupling i frozen value =
      coupling (WithLp.toLp p (i.insertNth value frozen)) := by
  rfl

end PALM

namespace lp

section

variable {I : Type v} [Finite I]
variable {H : I → Type u}
variable [∀ i, NormedAddCommGroup (H i)]

/-- A coordinate slice through a base family changes only the `i`th coordinate and packages the
resulting family as an element of the finite Hilbert direct sum. -/
@[expose] noncomputable def coordinateSlice (x : ∀ i, H i) (i : I) (y : H i) : lp H 2 :=
  let _ : DecidableEq I := Classical.decEq I
  ⟨Function.update x i y, Memℓp.all _⟩

/-- Evaluating the updated coordinate of a coordinate slice returns the inserted value. -/
@[simp] theorem coordinateSlice_apply_self (x : ∀ i, H i) (i : I) (y : H i) :
    coordinateSlice x i y i = y := by
  classical
  simp [coordinateSlice]

/-- Away from the distinguished index, a coordinate slice agrees with the base family. -/
@[simp] theorem coordinateSlice_apply_of_ne (x : ∀ i, H i) {i j : I} (hji : j ≠ i) (y : H i) :
    coordinateSlice x i y j = x j := by
  classical
  simp [coordinateSlice, Function.update, hji]

end

variable {I : Type v} [Fintype I] {H : I → Type u}
variable [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]

/-- A coordinate slice through a fixed base family preserves affine combinations in its
active coordinate. -/
theorem coordinateSlice_convexCombination
    (x₀ : ∀ i, H i) (i : I) (x y : H i) (α : ℝ) :
    α • coordinateSlice x₀ i x + (1 - α) • coordinateSlice x₀ i y =
      coordinateSlice x₀ i (α • x + (1 - α) • y) := by
  apply lp.ext
  funext j
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply]
  by_cases hj : j = i
  · subst j
    simp only [coordinateSlice_apply_self]
  · simp only [coordinateSlice_apply_of_ne _ hj, ← add_smul]
    rw [add_comm α (1 - α), sub_add_cancel, one_smul]

end lp
