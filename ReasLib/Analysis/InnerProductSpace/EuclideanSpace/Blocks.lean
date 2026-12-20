/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Qiming Dai, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace.Coordinates
public import Mathlib.LinearAlgebra.Pi

/-!
# Block coordinates in finite Euclidean spaces

A vector with `m * n` coordinates can be identified linearly with `m` blocks of
length `n`. The block maps split and flatten vectors, sum their blocks, and
embed a vector diagonally by repeating it in every block. Dot products decompose
into blockwise sums, and the adjoint of diagonal embedding adds the blocks.

A separate linear equivalence appends a scalar as the last coordinate of a
vector, with formulas for the original coordinates and the added coordinate.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Sections 9, 16, and 19.
-/

public section

/-- Linear equivalence between `EuclideanSpace Real (Fin (m * n))` and block vectors. -/
@[expose] noncomputable def euclideanSpace_equiv_prod_block {n m : Nat} :
    EuclideanSpace Real (Fin (m * n)) ≃ₗ[Real] (Fin m → EuclideanSpace Real (Fin n)) := by
  classical
  have hcard : Fintype.card (Fin m × Fin n) = m * n := by
    simp
  let efinProd : Fin m × Fin n ≃ Fin (m * n) :=
    Fintype.equivFinOfCardEq hcard
  let efin : Fin (m * n) ≃ Fin m × Fin n := efinProd.symm
  let e1 :
      EuclideanSpace Real (Fin (m * n)) ≃ₗ[Real] (Fin (m * n) → Real) :=
    (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin (m * n))).toLinearEquiv
  let e2 : (Fin (m * n) → Real) ≃ₗ[Real] (Fin m × Fin n → Real) :=
    LinearEquiv.piCongrLeft (R := Real) (φ := fun _ : Fin m × Fin n => Real) efin
  let e3 : (Fin m × Fin n → Real) ≃ₗ[Real] ((Σ i : Fin m, Fin n) → Real) :=
    (LinearEquiv.piCongrLeft (R := Real) (φ := fun _ : Fin m × Fin n => Real)
      (Equiv.sigmaEquivProd (Fin m) (Fin n))).symm
  let e4 : ((Σ i : Fin m, Fin n) → Real) ≃ₗ[Real] (Fin m → Fin n → Real) :=
    LinearEquiv.piCurry (R := Real) (κ := fun _ : Fin m => Fin n) (α := fun _ _ => Real)
  let e5 : (Fin m → Fin n → Real) ≃ₗ[Real] (Fin m → EuclideanSpace Real (Fin n)) :=
    LinearEquiv.piCongrRight (R := Real)
      (fun _ => (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm.toLinearEquiv)
  exact e1.trans (e2.trans (e3.trans (e4.trans e5)))

/-- Linear equivalence between `(Fin n → ℝ) × ℝ` and `ℝ^{n+1}` via append. -/
@[expose] noncomputable def prodLinearEquiv_append {n : Nat} :
    ((Fin n → Real) × Real) ≃ₗ[Real] EuclideanSpace Real (Fin (n + 1)) := by
  classical
  let eN : (Fin n → Real) ≃ₗ[Real] EuclideanSpace Real (Fin n) :=
    (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm.toLinearEquiv
  let e1 : Real ≃ₗ[Real] EuclideanSpace Real (Fin 1) :=
    ((ContinuousLinearEquiv.funUnique (ι := Fin 1) (R := Real) (M := Real)).symm.toLinearEquiv.trans
      (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm.toLinearEquiv)
  let g :
      ((Fin n → Real) × Real) ≃ₗ[Real]
        (EuclideanSpace Real (Fin n) × EuclideanSpace Real (Fin 1)) :=
    LinearEquiv.prodCongr eN e1
  exact g.trans (appendAffineEquiv n 1).linear

/-- The append equivalence places the coordinate function first and the scalar last. -/
theorem prodLinearEquiv_append_apply {n : Nat} (x : Fin n → ℝ) (μ : ℝ) :
    prodLinearEquiv_append (x, μ) =
      (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin (n + 1))).symm
        (Fin.appendIsometry n 1 (x, fun _ => μ)) := by
  let eₙ := EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin n)
  let e₁ := EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 1)
  let p := (eₙ.symm x, e₁.symm (fun _ => μ))
  change (appendAffineEquiv n 1).linear p = _
  have h := DFunLike.congr_fun (appendAffineEquiv_eq_linear_toAffineEquiv n 1) p
  change appendAffineEquiv n 1 p = (appendAffineEquiv n 1).linear p at h
  rw [← h, appendAffineEquiv_apply]
  have hcoords : (eₙ p.1, e₁ p.2) = (x, fun _ => μ) :=
    Prod.ext (eₙ.apply_symm_apply x) (e₁.apply_symm_apply (fun _ => μ))
  change (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin (n + 1))).symm
    (Fin.appendIsometry n 1 (eₙ p.1, e₁ p.2)) = _
  rw [hcoords]

/-- Coordinate version of `prodLinearEquiv_append` landing in `Fin (n + 1) → Real`. -/
@[expose] noncomputable def prodLinearEquiv_append_coord (n : Nat) :
    ((Fin n → Real) × Real) ≃ₗ[Real] (Fin (n + 1) → Real) :=
  (prodLinearEquiv_append (n := n)).trans
    (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin (n + 1))).toLinearEquiv

/-- In the plain-coordinate append equivalence, the scalar occupies the last coordinate. -/
theorem prodLinearEquiv_append_coord_apply {n : Nat} (x : Fin n → ℝ) (μ : ℝ) :
    prodLinearEquiv_append_coord n (x, μ) = Fin.appendIsometry n 1 (x, fun _ => μ) := by
  let e := EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin (n + 1))
  change e (prodLinearEquiv_append (x, μ)) = _
  rw [prodLinearEquiv_append_apply]
  exact e.apply_symm_apply _

/-- The append equivalence preserves each coordinate of the vector at its corresponding initial
index. -/
lemma helperForTheorem_19_2_prodLinearEquivAppendCoord_castSucc
    {n : ℕ} (x0 : Fin n → ℝ) (μ0 : ℝ) (j0 : Fin n) :
    x0 j0 = (prodLinearEquiv_append_coord (n := n) (x0, μ0)) (Fin.castSucc j0) := by
  rw [prodLinearEquiv_append_coord_apply]
  change x0 j0 = Fin.append x0 (fun _ : Fin 1 => μ0) (Fin.castAdd 1 j0)
  simp

/-- The last coordinate of the append equivalence is the appended scalar. -/
lemma helperForTheorem_19_2_prodLinearEquivAppendCoord_last
    {n : ℕ} (x0 : Fin n → ℝ) (μ0 : ℝ) :
    μ0 = (prodLinearEquiv_append_coord (n := n) (x0, μ0)) (Fin.last n) := by
  rw [prodLinearEquiv_append_coord_apply]
  have hlast : Fin.natAdd n (0 : Fin 1) = Fin.last n := by
    simpa using (Fin.natAdd_last (n := n) (m := 0))
  rw [← hlast]
  change μ0 = Fin.append x0 (fun _ : Fin 1 => μ0) (Fin.natAdd n 0)
  simp

open scoped BigOperators

/-- The coordinate-sum linear map on function blocks. -/
@[expose] def sumLinearMapFun {n m : Nat} :
    (Fin m → (Fin n → Real)) →ₗ[Real] (Fin n → Real) :=
  { toFun := fun x => ∑ i, x i
    map_add' := by
      intro x y
      simp [Finset.sum_add_distrib]
    map_smul' := by
      intro r x
      simpa using
        (Finset.smul_sum (s := (Finset.univ : Finset (Fin m)))
          (f := fun i => x i) (r := r)).symm }

/-- Linear equivalence between `Fin (m * n) → Real` and block functions. -/
@[expose] noncomputable def blockEquivFun {n m : Nat} :
    (Fin (m * n) → Real) ≃ₗ[Real] (Fin m → (Fin n → Real)) := by
  classical
  let e0 :=
    (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin (m * n))).symm.toLinearEquiv
  let e1 := euclideanSpace_equiv_prod_block (n := n) (m := m)
  let e2 :=
    LinearEquiv.piCongrRight (R := Real) (ι := Fin m) (fun _ =>
      (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).toLinearEquiv)
  exact e0.trans (e1.trans e2)

/-- Block-sum linear map on function spaces. -/
@[expose] noncomputable def blockSumLinearMapFun {n m : Nat} :
    (Fin (m * n) → Real) →ₗ[Real] (Fin n → Real) :=
  (sumLinearMapFun (n := n) (m := m)).comp
    (blockEquivFun (n := n) (m := m)).toLinearMap

namespace EuclideanSpace

open scoped Matrix

/-- Block projection linear map extracting the `i`-th block. -/
@[expose] noncomputable def blockProjCoord {n m : Nat} (i : Fin m) :
    (Fin (m * n) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  (LinearMap.proj i).comp (blockEquivFun (n := n) (m := m)).toLinearMap

/-- Flatten a block family into a single vector. -/
@[expose] noncomputable def unblock {n m : Nat} :
    (Fin m → Fin n → ℝ) →ₗ[ℝ] (Fin (m * n) → ℝ) :=
  (blockEquivFun (n := n) (m := m)).symm.toLinearMap

/-- Unblocking followed by block projection recovers the original block. -/
lemma blockProjCoord_unblock {n m : Nat} (i : Fin m)
    (x : Fin m → Fin n → ℝ) :
    blockProjCoord (n := n) (m := m) i (unblock (n := n) (m := m) x) =
      x i := by
  change blockEquivFun (blockEquivFun.symm x) i = x i
  exact congrFun (blockEquivFun.apply_symm_apply x) i

/-- Unblocking the block projections recovers the original vector. -/
lemma unblock_blockProjCoord {n m : Nat} (x : Fin (m * n) → ℝ) :
    unblock (n := n) (m := m)
        (fun i => blockProjCoord (n := n) (m := m) i x) = x := by
  change blockEquivFun.symm (blockEquivFun x) = x
  exact blockEquivFun.symm_apply_apply x

/-- Diagonal embedding into the flattened space. -/
@[expose] noncomputable def blockDiagCoord {n m : Nat} :
    (Fin n → ℝ) →ₗ[ℝ] (Fin (m * n) → ℝ) :=
  (unblock (n := n) (m := m)).comp (LinearMap.const (R := ℝ))

/-- Block projection of the diagonal embedding is the identity. -/
lemma blockProjCoord_blockDiagCoord {n m : Nat} (i : Fin m) (x : Fin n → ℝ) :
    blockProjCoord (n := n) (m := m) i (blockDiagCoord (n := n) (m := m) x) =
      x := by
  change blockProjCoord i (unblock (fun _ => x)) = x
  exact blockProjCoord_unblock i (fun _ => x)

/-- Each block projection is surjective. -/
lemma blockProjCoord_surjective {n m : Nat} (i : Fin m) :
    Function.Surjective (blockProjCoord (n := n) (m := m) i) := by
  intro y
  exact ⟨blockDiagCoord y, blockProjCoord_blockDiagCoord i y⟩

/-- Diagonal embedding as a linear map on Euclidean space. -/
@[expose] noncomputable def blockDiag {n m : Nat} :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m * n)) :=
  (EuclideanSpace.equiv (ι := Fin (m * n)) (𝕜 := ℝ)).symm.toLinearMap
    ∘ₗ (blockDiagCoord (n := n) (m := m))
    ∘ₗ (EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ)).toLinearMap

/-- Block projection as a linear map on Euclidean space. -/
@[expose] noncomputable def blockProj {n m : Nat} (i : Fin m) :
    EuclideanSpace ℝ (Fin (m * n)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ)).symm.toLinearMap
    ∘ₗ (blockProjCoord (n := n) (m := m) i)
    ∘ₗ (EuclideanSpace.equiv (ι := Fin (m * n)) (𝕜 := ℝ)).toLinearMap

/-- In coordinates, the Euclidean diagonal flattens the constant block family. -/
lemma ofLp_blockDiag {n m : Nat} (x : EuclideanSpace ℝ (Fin n)) :
    (blockDiag (n := n) (m := m) x : Fin (m * n) → ℝ) =
      blockDiagCoord (n := n) (m := m) (x : Fin n → ℝ) := by
  rfl

/-- The coordinates of the Euclidean block projection are the corresponding coordinate block. -/
lemma ofLp_blockProj {n m : Nat} (i : Fin m)
    (y : EuclideanSpace ℝ (Fin (m * n))) :
    (blockProj (n := n) (m := m) i y : Fin n → ℝ) =
      blockProjCoord (n := n) (m := m) i (y : Fin (m * n) → ℝ) := by
  rfl

/-- Block projection of the diagonal embedding is the identity on Euclidean space. -/
lemma blockProj_blockDiag {n m : Nat} (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    blockProj (n := n) (m := m) i
        (blockDiag (n := n) (m := m) x) =
      x := by
  ext j
  simp [ofLp_blockProj, ofLp_blockDiag,
    blockProjCoord_blockDiagCoord]

/-- Evaluate the block projection via the canonical index equivalence. -/
lemma blockProjCoord_apply {n m : Nat} (i : Fin m) (x : Fin (m * n) → ℝ)
    (j : Fin n) :
    (blockProjCoord (n := n) (m := m) i x) j =
      x ((Fintype.equivFinOfCardEq (by simp) : Fin m × Fin n ≃ Fin (m * n)) (i, j)) := by
  classical
  simp [blockProjCoord, blockEquivFun,
    euclideanSpace_equiv_prod_block, Sigma.curry,
    piCongrLeft_symm_apply_const, piCongrLeft_apply_const]

/-- Evaluate unblocking via the canonical index equivalence. -/
lemma unblock_apply {n m : Nat} (xStar : Fin m → Fin n → ℝ) (i : Fin m)
    (j : Fin n) :
    (unblock (n := n) (m := m) xStar)
        ((Fintype.equivFinOfCardEq (by simp) : Fin m × Fin n ≃ Fin (m * n)) (i, j)) =
      xStar i j := by
  classical
  simp [unblock, blockEquivFun, blockEquivFun,
    euclideanSpace_equiv_prod_block, Sigma.uncurry]

/-- Dot product against an unblocked vector splits by blocks. -/
lemma dotProduct_unblock {n m : Nat}
    (xStar : Fin m → Fin n → ℝ) (x : Fin (m * n) → ℝ) :
    dotProduct x (unblock (n := n) (m := m) xStar) =
      ∑ i : Fin m,
        dotProduct (blockProjCoord (n := n) (m := m) i x) (xStar i) := by
  classical
  let e : Fin m × Fin n ≃ Fin (m * n) := Fintype.equivFinOfCardEq (by simp)
  have hsum :
      ∑ k : Fin (m * n), x k * (unblock (n := n) (m := m) xStar) k =
        ∑ p : Fin m × Fin n, x (e p) * (unblock (n := n) (m := m) xStar) (e p) := by
    refine Fintype.sum_equiv (e := e.symm)
      (f := fun k => x k * (unblock (n := n) (m := m) xStar) k)
      (g := fun p => x (e p) * (unblock (n := n) (m := m) xStar) (e p)) ?_
    intro k
    simp [e]
  have hsum' :
      ∑ p : Fin m × Fin n, x (e p) * (unblock (n := n) (m := m) xStar) (e p) =
        ∑ i : Fin m, ∑ j : Fin n, x (e (i, j)) * xStar i j := by
    have hrewrite :
        (fun p : Fin m × Fin n => x (e p) *
            (unblock (n := n) (m := m) xStar) (e p)) =
          fun p : Fin m × Fin n => x (e p) * xStar p.1 p.2 := by
      funext p
      rcases p with ⟨i, j⟩
      simp [unblock_apply, e]
    simpa [hrewrite] using
      (Fintype.sum_prod_type (f := fun p : Fin m × Fin n => x (e p) * xStar p.1 p.2))
  calc
    dotProduct x (unblock (n := n) (m := m) xStar) =
        ∑ k : Fin (m * n), x k * (unblock (n := n) (m := m) xStar) k := by
      simp [dotProduct]
    _ = ∑ p : Fin m × Fin n, x (e p) * (unblock (n := n) (m := m) xStar) (e p) := hsum
    _ = ∑ i : Fin m, ∑ j : Fin n, x (e (i, j)) * xStar i j := hsum'
    _ = ∑ i : Fin m,
        dotProduct (blockProjCoord (n := n) (m := m) i x) (xStar i) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      simp [dotProduct, blockProjCoord_apply, e]

/-- Dot product with an unblocked vector splits symmetrically by blocks. -/
lemma unblock_dotProduct {n m : Nat}
    (xStar : Fin m → Fin n → ℝ) (x : Fin (m * n) → ℝ) :
    dotProduct (unblock (n := n) (m := m) xStar) x =
      ∑ i : Fin m,
        dotProduct (xStar i) (blockProjCoord (n := n) (m := m) i x) := by
  classical
  simpa [dotProduct_comm] using
    (dotProduct_unblock (n := n) (m := m) (xStar := xStar) (x := x))

/-- The adjoint of the diagonal embedding is the sum of block projections. -/
lemma adjoint_blockDiag {n m : Nat} :
    (LinearMap.adjoint (blockDiag (n := n) (m := m))) =
      ∑ i : Fin m, blockProj (n := n) (m := m) i := by
  classical
  symm
  refine
    (LinearMap.eq_adjoint_iff
        (A := ∑ i : Fin m, blockProj (n := n) (m := m) i)
        (B := blockDiag (n := n) (m := m))).2 ?_
  intro x y
  have hsum :
      (y.ofLp) ⬝ᵥ ∑ c : Fin m, (blockProjCoord (n := n) (m := m) c) x.ofLp =
        ∑ c : Fin m, (y.ofLp) ⬝ᵥ (blockProjCoord (n := n) (m := m) c) x.ofLp := by
    simpa using
      (dotProduct_sum (u := y.ofLp) (s := (Finset.univ : Finset (Fin m)))
        (v := fun c => (blockProjCoord (n := n) (m := m) c) x.ofLp))
  have hdot' :
      blockDiagCoord (n := n) (m := m) y.ofLp ⬝ᵥ x.ofLp =
        ∑ c : Fin m, (y.ofLp) ⬝ᵥ (blockProjCoord (n := n) (m := m) c) x.ofLp := by
    have hdot'' :
        dotProduct x.ofLp (unblock (n := n) (m := m) (fun _ => y.ofLp)) =
          ∑ c : Fin m,
            dotProduct (blockProjCoord (n := n) (m := m) c x.ofLp) (y.ofLp) := by
      simpa using
        (dotProduct_unblock (n := n) (m := m)
          (xStar := fun _ => y.ofLp) (x := x.ofLp))
    have hdot''' :
        unblock (n := n) (m := m) (fun _ => y.ofLp) ⬝ᵥ x.ofLp =
          ∑ c : Fin m, (y.ofLp) ⬝ᵥ (blockProjCoord (n := n) (m := m) c) x.ofLp := by
      simpa [dotProduct_comm] using hdot''
    exact hdot'''
  have hdot :
      (y.ofLp) ⬝ᵥ ∑ c : Fin m, (blockProjCoord (n := n) (m := m) c) x.ofLp =
        blockDiagCoord (n := n) (m := m) y.ofLp ⬝ᵥ x.ofLp := by
    exact hsum.trans hdot'.symm
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, LinearMap.sum_apply,
    WithLp.ofLp_sum, ofLp_blockProj, ofLp_blockDiag] using hdot

end EuclideanSpace
