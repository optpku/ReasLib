/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Rank bounds from vanishing column products

Suppose that for every tuple of `q > 1` rows of a matrix over a field,
the sum over columns of the products of the selected entries is zero.
The matrix then has rank at most half its number of columns. The
formal statement includes a `q`-th root of `-1` hypothesis, which the
proof leaves unused.

Multilinearity extends the vanishing condition to the row span.
Taking coordinatewise `(q - 1)`-st powers of a basis normalized at
pivot columns gives an equally large independent family in the
orthogonal complement for the dot product.
-/

open scoped BigOperators

public section

namespace Matrix

variable {K : Type*} [Field K] {q n m : ℕ}

set_option linter.unusedVariables false in
/-- If the sum of the `q`-fold column products vanishes for every `q`-tuple of
row indices, and `K` contains an element whose `q`-th power is `-1`, then the
rank of the matrix is at most half its width.
The proof also works without the root assumption `hω`. -/
theorem rank_le_half_width_of_vanishing_qfold_column_products
    (A : Matrix (Fin n) (Fin m) K) (hq : 1 < q) (hω : ∃ ω : K, ω ^ q = -1)
    (hvanish : ∀ rows : Fin q → Fin n, ∑ j, ∏ t, A (rows t) j = 0) :
    A.rank ≤ m / 2 := by
  classical
  let V := Submodule.span K (Set.range A.row)
  let eval (j : Fin m) : Module.Dual K V := (LinearMap.proj j).comp V.subtype
  have hspan : Submodule.span K (Set.range eval) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro x hx
    by_contra! h
    exact hx (Subtype.ext (funext fun j ↦ h (eval j) ⟨j, rfl⟩))
  obtain ⟨ι, pivot, hpivot, hbspan, hli⟩ := exists_linearIndependent' K eval
  letI : Fintype ι := Fintype.ofInjective pivot hpivot
  let b := Module.Basis.mk hli (by rw [hbspan, hspan])
  let x (i : ι) : V := (Module.evalEquiv K V).symm (b.dualBasis i)
  have hx (i j : ι) : (x i : Fin m → K) (pivot j) = if j = i then 1 else 0 := by
    change eval (pivot j) (x i) = _
    rw [Module.apply_evalEquiv_symm_apply]
    simpa only [b, Module.Basis.mk_apply, Function.comp_apply] using b.dualBasis_apply_self i j
  let f : MultilinearMap K (fun _ : Fin q => Fin m → K) K :=
    ∑ j : Fin m, (MultilinearMap.mkPiAlgebra K (Fin q) K).compLinearMap
      (fun _ ↦ LinearMap.proj j)
  have hf (v : Fin q → V) : f (fun t ↦ (v t : Fin m → K)) = 0 := by
    have hv (t : Fin q) : ∃ c : Fin n → K, ∑ i, c i • A.row i = (v t : Fin m → K) :=
      (Submodule.mem_span_range_iff_exists_fun K).mp (v t).property
    choose c hc using hv
    rw [show (fun t ↦ (v t : Fin m → K)) = fun t ↦ ∑ i, c t i • A.row i from
      funext fun t ↦ (hc t).symm, f.map_sum]
    simp only [f.map_smul_univ, f, _root_.sum_apply, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply, LinearMap.proj_apply, Matrix.row] at *
    simp [hvanish]
  let B : LinearMap.BilinForm K (Fin m → K) := dotProductBilin K K
  have hB : B.Nondegenerate := by
    refine ⟨?_, ?_⟩
    · intro z hz
      funext j
      simpa [B, dotProductBilin] using hz (Pi.single j 1)
    · intro z hz
      funext j
      simpa [B, dotProductBilin] using hz (Pi.single j 1)
  let y (i : ι) : B.orthogonal V := ⟨fun j ↦ (x i : Fin m → K) j ^ (q - 1), by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro v hv
    let q₀ : Fin q := ⟨0, by omega⟩
    have hh := hf (Function.update (fun _ ↦ x i) q₀ ⟨v, hv⟩)
    change ∑ j, v j * (x i : Fin m → K) j ^ (q - 1) = 0
    simp only [f, _root_.sum_apply, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply, LinearMap.proj_apply] at hh
    convert hh using 2 with j _
    rw [show (fun t ↦ (Function.update (fun _ ↦ x i) q₀ ⟨v, hv⟩ t : Fin m → K) j) =
      Function.update (fun _ ↦ (x i : Fin m → K) j) q₀ (v j) from
        funext (Function.apply_update (fun _ (z : V) ↦ (z : Fin m → K) j) _ _ _)]
    simp [Finset.prod_update_of_mem, Finset.sdiff_singleton_eq_erase]⟩
  let restrict : B.orthogonal V →ₗ[K] (ι → K) :=
    LinearMap.pi fun i ↦ (LinearMap.proj (pivot i)).comp (B.orthogonal V).subtype
  have hy (i : ι) : restrict (y i) = Pi.single i 1 := by
    funext j
    change ((x i : Fin m → K) (pivot j)) ^ (q - 1) = _
    rw [hx]
    rw [Pi.single_apply]
    split <;> simp [show q - 1 ≠ 0 by omega]
  have hyli : LinearIndependent K y := by
    apply LinearIndependent.of_comp restrict
    convert (Pi.basisFun K ι).linearIndependent using 1
    exact funext fun i ↦ (hy i).trans (Pi.basisFun_apply K ι i).symm
  have hdim := hyli.fintype_card_le_finrank
  rw [LinearMap.BilinForm.finrank_orthogonal hB, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
  rw [rank_eq_finrank_span_row]
  change Module.finrank K V ≤ m / 2
  have hbcard : Module.finrank K V = Fintype.card ι :=
    Subspace.dual_finrank_eq.symm.trans (Module.finrank_eq_card_basis b)
  omega

end Matrix
