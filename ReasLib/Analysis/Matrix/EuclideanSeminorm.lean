/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
-/

module

public import ReasLib.Analysis.Seminorm.BilinearForm
public import ReasLib.Analysis.Seminorm.QuadraticDistance
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
import ReasLib.Analysis.Matrix.EuclideanAction
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Matrix.Hermitian

/-!
# Matrix-induced Euclidean seminorms and their duals

A real rectangular matrix `A` pulls back the Euclidean norm to the
seminorm `x ↦ ‖A x‖`. The module gives both a row-pairing formula and
a quadratic-form formula using the Gram matrix `Aᵀ A`. For full
column rank, this is a norm and its dual is the square root of the
quadratic form of `(Aᵀ A)⁻¹`.

A positive-definite matrix `G` also defines a norm directly through
its quadratic form. Its dual is the support function of the primal unit
ball and has the corresponding inverse-matrix formula. The quadratic
prox function is half the squared distance in the `G`-norm.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course* (2004), Chapter 7.
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace Matrix

variable {m n : ℕ}

/-- The seminorm on `ℝⁿ` obtained by pulling back the Euclidean norm on `ℝᵐ`
along the action of a real `m × n` matrix `A`. It is a norm when `A` has full column rank. -/
@[expose] def euclideanSeminorm (A : Matrix (Fin m) (Fin n) ℝ) :
    Seminorm ℝ (EuclideanSpace ℝ (Fin n)) :=
  Seminorm.comp (normSeminorm ℝ (EuclideanSpace ℝ (Fin m))) A.toEuclideanLin

/-- The induced Euclidean seminorm evaluates as `x ↦ ‖A x‖`. -/
theorem euclideanSeminorm_apply
    (A : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    euclideanSeminorm A x = ‖A.toEuclideanLin x‖ :=
  rfl

/-- If `A` has full column rank, the induced Euclidean seminorm is a genuine norm. -/
theorem euclideanSeminorm_isNorm
    (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : Function.Injective A.toEuclideanLin) :
    Seminorm.IsNorm (euclideanSeminorm A : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) := by
  exact Seminorm.IsNorm.comp_of_injective (p := normSeminorm ℝ (EuclideanSpace ℝ (Fin m)))
    inferInstance A.toEuclideanLin hA

/-- If `A` has full column rank, then the induced Euclidean seminorm vanishes only at the
origin. -/
theorem euclideanSeminorm_eq_zero_iff
    (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : Function.Injective A.toEuclideanLin) {x : EuclideanSpace ℝ (Fin n)} :
    euclideanSeminorm A x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    exact (euclideanSeminorm_isNorm A hA).eq_zero_of_map_eq_zero hx
  · rintro rfl
    simp [euclideanSeminorm_apply]

-- Proof sketch: unfold `euclideanSeminorm`, rewrite `‖A x‖^2` as
-- `⟪A x, A x⟫`, and identify this with the Gram quadratic form for `Aᵀ A`.
/-- The induced Euclidean seminorm is the square root of the quadratic form associated to the
Gram matrix `G = Aᵀ A`. -/
theorem euclideanSeminorm_eq_sqrt_gram
    (A : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    euclideanSeminorm A x =
      Real.sqrt (inner ℝ ((A.transpose * A).toEuclideanLin x) x) := by
  -- Rewrite `‖A x‖` as `√⟪A x, A x⟫`, then move one copy of `A` across the inner product.
  have hAdj : A.toEuclideanLin.adjoint = A.transpose.toEuclideanLin := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (toEuclideanLin_conjTranspose_eq_adjoint A).symm
  rw [euclideanSeminorm_apply, norm_eq_sqrt_real_inner]
  have hquad :
      inner ℝ (A.toEuclideanLin x) (A.toEuclideanLin x) =
        inner ℝ ((A.transpose * A).toEuclideanLin x) x := by
    calc
      inner ℝ (A.toEuclideanLin x) (A.toEuclideanLin x)
          = inner ℝ x (A.toEuclideanLin.adjoint (A.toEuclideanLin x)) := by
              rw [A.toEuclideanLin.adjoint_inner_right]
      _ = inner ℝ x (A.transpose.toEuclideanLin (A.toEuclideanLin x)) := by
            rw [hAdj]
      _ = inner ℝ x ((A.transpose * A).toEuclideanLin x) := by
            rw [toEuclideanLin_mul_apply]
      _ = inner ℝ ((A.transpose * A).toEuclideanLin x) x := by
            rw [real_inner_comm]
  rw [hquad]

/-- The Gram bilinear form attached to `A` evaluates to
`(x, y) ↦ ⟪(Aᵀ A) x, y⟫`. -/
private def gramBilin (A : Matrix (Fin m) (Fin n) ℝ) :
    LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin n)) :=
  (innerₗ (EuclideanSpace ℝ (Fin n))).compl₁₂ ((A.transpose * A).toEuclideanLin) LinearMap.id

/-- The Gram bilinear form pairs the Gram matrix applied to the first vector
with the second vector. -/
@[simp] private theorem gramBilin_apply
    (A : Matrix (Fin m) (Fin n) ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    gramBilin A x y = inner ℝ ((A.transpose * A).toEuclideanLin x) y :=
  rfl

/-- Injectivity of `A.toEuclideanLin` implies injectivity of the raw
matrix action `A.mulVec`. -/
private theorem mulVec_injective_of_toEuclideanLin_injective
    (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : Function.Injective A.toEuclideanLin) :
    Function.Injective A.mulVec := by
  intro x y hxy
  have hxy' : A.toEuclideanLin (WithLp.toLp 2 x) = A.toEuclideanLin (WithLp.toLp 2 y) := by
    simpa only [toEuclideanLin, toLpLin_toLp, toLin'_apply] using
      congrArg (WithLp.toLp 2) hxy
  have hEq := hA hxy'
  simpa using congrArg WithLp.ofLp hEq

/-- The Gram operator attached to `Aᵀ A` is self-adjoint. -/
private theorem gramMatrix_toEuclideanLin_adjoint_eq
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ((A.transpose * A).toEuclideanLin).adjoint = (A.transpose * A).toEuclideanLin := by
  have hGramTranspose :
      (A.transpose * A).transpose = A.transpose * A := by
    -- The Gram matrix is fixed by transpose, so its Euclidean operator is self-adjoint.
    simp [Matrix.transpose_mul]
  calc
    ((A.transpose * A).toEuclideanLin).adjoint
        = ((A.transpose * A).transpose).toEuclideanLin := by
            simpa only [conjTranspose_eq_transpose_of_trivial] using
              (toEuclideanLin_conjTranspose_eq_adjoint (A.transpose * A)).symm
    _ = (A.transpose * A).toEuclideanLin := by
          simp [hGramTranspose]

/-- The Gram bilinear form is symmetric because `Aᵀ A` is a
symmetric matrix. -/
private theorem gramBilin_isSymm
    (A : Matrix (Fin m) (Fin n) ℝ) :
    (gramBilin A).IsSymm := by
  refine ⟨fun x y => ?_⟩
  let G : Matrix (Fin n) (Fin n) ℝ := A.transpose * A
  have hGadj : G.toEuclideanLin.adjoint = G.toEuclideanLin := by
    simpa [G] using gramMatrix_toEuclideanLin_adjoint_eq A
  -- Move the Gram operator across the inner product, then use self-adjointness.
  calc
    gramBilin A x y = inner ℝ x (G.toEuclideanLin.adjoint y) := by
      rw [gramBilin_apply]
      simpa [G] using (G.toEuclideanLin.adjoint_inner_right x y).symm
    _ = inner ℝ x (G.toEuclideanLin y) := by rw [hGadj]
    _ = inner ℝ (G.toEuclideanLin y) x := by rw [real_inner_comm]
    _ = gramBilin A y x := by
      rw [gramBilin_apply]

/-- Full column rank makes the Gram bilinear form positive
definite. -/
private theorem gramBilin_posDef
    (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : Function.Injective A.toEuclideanLin) :
    (gramBilin A).toQuadraticMap.PosDef := by
  intro x hx
  have hxNorm : 0 < euclideanSeminorm A x :=
    lt_of_le_of_ne (apply_nonneg _ _) fun hz ↦
      hx ((euclideanSeminorm_eq_zero_iff A hA).mp hz.symm)
  -- Rewrite positivity of the induced norm as positivity of the Gram quadratic form.
  rw [euclideanSeminorm_eq_sqrt_gram] at hxNorm
  simpa only [LinearMap.BilinMap.toQuadraticMap_apply, gramBilin_apply] using
    Real.sqrt_pos.1 hxNorm

/-- Full column rank makes the Gram matrix `Aᵀ A` positive
definite. -/
private theorem gramMatrix_posDef_of_toEuclideanLin_injective
    (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : Function.Injective A.toEuclideanLin) :
    (A.transpose * A).PosDef := by
  -- Transport full column rank from `toEuclideanLin` to the raw matrix action.
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.conjTranspose_mul_self A
      (mulVec_injective_of_toEuclideanLin_injective A hA)

/-- For a matrix of full column rank, the Euclidean actions of the Gram matrix and
its inverse compose to the identity. -/
private theorem gramMatrix_toEuclideanLin_inv_apply
    (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : Function.Injective A.toEuclideanLin)
    (g : EuclideanSpace ℝ (Fin n)) :
    let G : Matrix (Fin n) (Fin n) ℝ := A.transpose * A
    G.toEuclideanLin (G⁻¹.toEuclideanLin g) = g := by
  let G : Matrix (Fin n) (Fin n) ℝ := A.transpose * A
  change G.toEuclideanLin (G⁻¹.toEuclideanLin g) = g
  have hdet : IsUnit G.det :=
    (isUnit_iff_isUnit_det G).mp (gramMatrix_posDef_of_toEuclideanLin_injective A hA).isUnit
  rw [toEuclideanLin_mul_apply, mul_nonsing_inv G hdet]
  simp [toEuclideanLin]

/-- The Euclidean pullback seminorm agrees with the primal seminorm of the
positive-definite Gram bilinear form. -/
private theorem euclideanSeminorm_eq_gramBilin_primal
    (A : Matrix (Fin m) (Fin n) ℝ)
    (hPos : (gramBilin A).toQuadraticMap.PosDef) :
    euclideanSeminorm A = (gramBilin A).primalSeminorm hPos := by
  apply Seminorm.ext
  intro x
  -- Both seminorms are defined by the same Gram quadratic form.
  rw [LinearMap.BilinForm.primalSeminorm_apply]
  simpa only [gramBilin_apply] using euclideanSeminorm_eq_sqrt_gram A x

/-- The inverse Gram vector represents evaluation against `g`
through the Gram bilinear form. -/
private theorem gramBilin_inverseGram_apply
    (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : Function.Injective A.toEuclideanLin)
    (g x : EuclideanSpace ℝ (Fin n)) :
    gramBilin A (((A.transpose * A)⁻¹).toEuclideanLin g) x = inner ℝ g x := by
  let G : Matrix (Fin n) (Fin n) ℝ := A.transpose * A
  -- Collapse `G ∘ G⁻¹` on the matrix side before comparing inner products.
  have hGramInv : G.toEuclideanLin (G⁻¹.toEuclideanLin g) = g := by
    simpa [G] using gramMatrix_toEuclideanLin_inv_apply A hA g
  change inner ℝ (G.toEuclideanLin (G⁻¹.toEuclideanLin g)) x = inner ℝ g x
  rw [hGramInv]

/-- The dual preimage for the Gram bilinear form pairs
with `g` as the inverse-Gram quadratic form. -/
private theorem gramBilin_dualPreimage_eval_eq_inverseGram
    (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : Function.Injective A.toEuclideanLin)
    (g : EuclideanSpace ℝ (Fin n)) :
    let B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin n)) := gramBilin A
    let hPos : B.toQuadraticMap.PosDef := gramBilin_posDef A hA
    let G : Matrix (Fin n) (Fin n) ℝ := A.transpose * A
    let φ : Module.Dual ℝ (EuclideanSpace ℝ (Fin n)) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) g).toLinearMap
    φ (B.dualPreimage hPos φ) = inner ℝ g (G⁻¹.toEuclideanLin g) := by
  let B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin n)) := gramBilin A
  let hPos : B.toQuadraticMap.PosDef := gramBilin_posDef A hA
  let hSymm : B.IsSymm := gramBilin_isSymm A
  let G : Matrix (Fin n) (Fin n) ℝ := A.transpose * A
  let φ : Module.Dual ℝ (EuclideanSpace ℝ (Fin n)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) g).toLinearMap
  -- Compare the dual-preimage evaluation with the inverse-Gram vector through symmetry of `B`.
  calc
    φ (B.dualPreimage hPos φ)
        = B (G⁻¹.toEuclideanLin g) (B.dualPreimage hPos φ) := by
            simpa [B, G, φ] using
              (gramBilin_inverseGram_apply A hA g (B.dualPreimage hPos φ)).symm
    _ = B (B.dualPreimage hPos φ) (G⁻¹.toEuclideanLin g) := by
          exact hSymm.eq _ _
    _ = φ (G⁻¹.toEuclideanLin g) := by
          exact B.dualPreimage_apply hPos φ (G⁻¹.toEuclideanLin g)
    _ = inner ℝ g (G⁻¹.toEuclideanLin g) := by
          rfl

-- Expand the Euclidean norm of `A x` using the squares of its coordinates.
-- These coordinates are the pairings with the rows of `A`, equivalently the columns of `Aᵀ`.
/-- The induced Euclidean seminorm is the square root of the sum of the squared pairings with the
columns of `Aᵀ`, i.e. the rows of `A`. -/
theorem euclideanSeminorm_eq_sqrt_sum_row_pairings
    (A : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    euclideanSeminorm A x =
      Real.sqrt (∑ i : Fin m, (A i ⬝ᵥ x.ofLp) ^ (2 : ℕ)) := by
  -- Expand the Euclidean norm of `A x` coordinatewise and rewrite each coordinate as a row pairing.
  rw [euclideanSeminorm_apply, EuclideanSpace.norm_eq]
  change Real.sqrt (∑ i : Fin m, ‖(A.toEuclideanLin x).ofLp i‖ ^ (2 : ℕ)) = _
  simp only [toEuclideanLin, ofLp_toLpLin, toLin'_apply, mulVec, Real.norm_eq_abs, sq_abs]

/-- If `A` has full column rank, then the dual norm of the induced Euclidean
seminorm is `g ↦ √⟪g, (Aᵀ A)⁻¹ g⟫`. -/
theorem dualNorm_euclideanSeminorm_eq_sqrt_inverse_gram
    (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : Function.Injective A.toEuclideanLin) (g : EuclideanSpace ℝ (Fin n)) :
    @Seminorm.dualNorm _ _ _ (euclideanSeminorm A) _ (euclideanSeminorm_isNorm A hA) g =
      Real.sqrt (inner ℝ g (((A.transpose * A)⁻¹).toEuclideanLin g)) := by
  let B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin n)) := gramBilin A
  let hPos : B.toQuadraticMap.PosDef := gramBilin_posDef A hA
  let hSymm : B.IsSymm := gramBilin_isSymm A
  let G : Matrix (Fin n) (Fin n) ℝ := A.transpose * A
  let φ : Module.Dual ℝ (EuclideanSpace ℝ (Fin n)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) g).toLinearMap
  have hPrimal :
      euclideanSeminorm A = B.primalSeminorm hPos :=
    euclideanSeminorm_eq_gramBilin_primal A hPos
  have hDualValue :
      φ (B.dualPreimage hPos φ) = inner ℝ g (G⁻¹.toEuclideanLin g) := by
    exact gramBilin_dualPreimage_eval_eq_inverseGram A hA g
  -- The two primal seminorms have the same unit ball, so their support values agree.
  calc
    @Seminorm.dualNorm _ _ _ (euclideanSeminorm A) _ (euclideanSeminorm_isNorm A hA) g =
        Seminorm.dualNorm (B.primalSeminorm hPos) g := by
          rw [Seminorm.dualNorm_apply, Seminorm.dualNorm_apply, hPrimal]
    _ = B.dualNorm hPos φ :=
      LinearMap.BilinForm.seminormDualNorm_eq_dualNorm_toDual B hPos g
    _ =
        Real.sqrt (φ (B.dualPreimage hPos φ)) := by
          exact LinearMap.BilinForm.dualNorm_apply B hSymm hPos φ
    _ = Real.sqrt (inner ℝ g (G⁻¹.toEuclideanLin g)) := by
          rw [hDualValue]

end Matrix

section

variable {n : ℕ}

/-- The bilinear form of a real matrix `G` is the Euclidean pairing
`(x, y) ↦ ⟪Gx, y⟫`. -/
private def matrixBilin (G : Matrix (Fin n) (Fin n) ℝ) :
    LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin n)) :=
  (innerₗ (EuclideanSpace ℝ (Fin n))).compl₁₂ G.toEuclideanLin LinearMap.id

/-- A positive-definite matrix induces a symmetric Euclidean bilinear form. -/
private theorem matrixToBilinForm_isSymm_of_posDef
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) :
    (matrixBilin G).IsSymm := by
  refine ⟨fun x y => ?_⟩
  change inner ℝ (G.toEuclideanLin x) y = inner ℝ (G.toEuclideanLin y) x
  rw [real_inner_comm x (G.toEuclideanLin y)]
  exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr hG.isHermitian) x y

/-- The quadratic map of the Euclidean bilinear form of a positive-definite matrix
is strictly positive on every nonzero vector. -/
private theorem matrixToBilinForm_posDef_of_posDef
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) :
    (matrixBilin G).toQuadraticMap.PosDef := by
  intro x hx
  have hx' : x.ofLp ≠ 0 := by
    intro h
    apply hx
    ext i
    exact congrFun h i
  change 0 < inner ℝ (G.toEuclideanLin x) x
  rw [real_inner_comm x (G.toEuclideanLin x), Matrix.inner_toEuclideanLin_eq_dotProduct_mulVec]
  simpa only [star_trivial] using hG.dotProduct_mulVec_pos hx'

/-- A positive-definite matrix `G` induces the seminorm `x ↦ √⟪Gx, x⟫` on
Euclidean space via the bilinear form `(x, y) ↦ ⟪Gx, y⟫`. -/
def positiveDefMatrixNorm
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) :
    Seminorm ℝ (EuclideanSpace ℝ (Fin n)) :=
  LinearMap.BilinForm.primalSeminorm
    (matrixBilin G)
    (matrixToBilinForm_posDef_of_posDef G hG)

/-- The seminorm induced by a positive-definite matrix vanishes only at the origin. -/
instance positiveDefMatrixNorm_isNorm
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) :
    (positiveDefMatrixNorm G hG).IsNorm :=
  LinearMap.BilinForm.primalSeminorm_isNorm
    (matrixBilin G)
    (matrixToBilinForm_posDef_of_posDef G hG)

namespace PositiveDefMatrixNorm

/- Lean notation for the primal norm induced by a positive-definite matrix. -/
scoped notation:max "‖" x "‖[" G "]" =>
  positiveDefMatrixNorm (Subtype.val G) (Subtype.property G) x

/- Lean notation for the dual norm induced by a positive-definite matrix. -/
scoped notation:max "‖" s "‖[" G ",*]" =>
  Seminorm.dualNorm (positiveDefMatrixNorm (Subtype.val G) (Subtype.property G)) s

end PositiveDefMatrixNorm

open scoped PositiveDefMatrixNorm

/-- The norm induced by a positive-definite matrix `G` evaluates at `x` to
`√⟪Gx, x⟫`. -/
theorem positiveDefMatrixNorm_def
    (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef}) (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖[G] = Real.sqrt (inner ℝ (G.1.toEuclideanLin x) x) :=
  LinearMap.BilinForm.primalSeminorm_apply
    (matrixBilin G.1) (matrixToBilinForm_posDef_of_posDef G.1 G.2) x

/-- Squaring the primal `G`-norm recovers the quadratic form `⟪Gx, x⟫`. -/
lemma positiveDefMatrixNorm_sq_eq_inner
    (G : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖[G] ^ (2 : ℕ) =
      inner ℝ ((Matrix.toEuclideanLin G.1) x) x := by
  have hnonneg : 0 ≤ inner ℝ (G.1.toEuclideanLin x) x := by
    rw [real_inner_comm, Matrix.inner_toEuclideanLin_eq_dotProduct_mulVec]
    simpa only [star_trivial] using G.2.posSemidef.dotProduct_mulVec_nonneg x.ofLp
  -- Square the defining square root after recording the positivity of the quadratic form.
  rw [positiveDefMatrixNorm_def, Real.sq_sqrt hnonneg]

/-- The quadratic prox function centered at `x₀` for the norm induced by a positive-definite
matrix `G` evaluates at `x` to `(1 / 2) ‖x - x₀‖_G²`. -/
@[simp] theorem positiveDefMatrixNorm_quadraticDistanceTo_apply
    (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef})
    (x0 x : EuclideanSpace ℝ (Fin n)) :
    (positiveDefMatrixNorm G.1 G.2).quadraticDistanceTo x0 x =
      (1 / 2 : ℝ) * ‖x - x0‖[G] ^ (2 : ℕ) :=
  rfl

/-- The dual norm induced by a positive-definite matrix `G` is the support function
of the closed `G`-unit ball under the Euclidean pairing. -/
theorem positiveDefMatrixNorm_dualNorm_apply
    (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef}) (s : EuclideanSpace ℝ (Fin n)) :
    ‖s‖[G,*] =
      sSup ((fun x : EuclideanSpace ℝ (Fin n) ↦ inner ℝ s x) '' {x | ‖x‖[G] ≤ 1}) :=
  Seminorm.dualNorm_apply (positiveDefMatrixNorm G.1 G.2) s

/-- The Euclidean actions of a positive-definite matrix and its inverse compose
to the identity. -/
private theorem posDef_toEuclideanLin_inv_comp
    (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef}) (s : EuclideanSpace ℝ (Fin n)) :
    G.1.toEuclideanLin (G.1⁻¹.toEuclideanLin s) = s := by
  have hdet : IsUnit G.1.det := (Matrix.isUnit_iff_isUnit_det G.1).mp G.2.isUnit
  rw [Matrix.toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv G.1 hdet]
  simp [Matrix.toEuclideanLin]

/-- For the bilinear form induced by a positive-definite matrix `G`, the dual
preimage of the Riesz covector of `s` is the vector `G⁻¹s`. -/
private theorem matrixBilinDualPreimage_eq_inv_toEuclideanLin
    (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef}) (s : EuclideanSpace ℝ (Fin n)) :
    (matrixBilin G.1).dualPreimage
        (matrixToBilinForm_posDef_of_posDef G.1 G.2)
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) s).toLinearMap) =
      G.1⁻¹.toEuclideanLin s := by
  let B := matrixBilin G.1
  let hPos : B.toQuadraticMap.PosDef := matrixToBilinForm_posDef_of_posDef G.1 G.2
  let hnd := B.nondegenerate_of_posDef hPos
  let φ := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) s).toLinearMap
  change B.dualPreimage hPos φ = G.1⁻¹.toEuclideanLin s
  -- Compare the two vectors through their evaluations against every second argument.
  apply (B.toDual hnd).injective
  ext y
  simp only [LinearMap.BilinForm.toDual_def, B.dualPreimage_apply]
  change inner ℝ s y = inner ℝ (G.1.toEuclideanLin (G.1⁻¹.toEuclideanLin s)) y
  rw [posDef_toEuclideanLin_inv_comp G s]

/-- The dual norm induced by a positive-definite matrix `G` evaluates at `s` to
`√⟪s, G⁻¹s⟫`. -/
theorem positiveDefMatrixNorm_dualNorm_eq_sqrt_inner_inv
    (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef}) (s : EuclideanSpace ℝ (Fin n)) :
    ‖s‖[G,*] = Real.sqrt (inner ℝ s (G.1⁻¹.toEuclideanLin s)) := by
  let B := matrixBilin G.1
  let hPos : B.toQuadraticMap.PosDef := matrixToBilinForm_posDef_of_posDef G.1 G.2
  let hSymm : B.IsSymm := matrixToBilinForm_isSymm_of_posDef G.1 G.2
  let φ := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) s
  -- Identify the support value with the bilinear-form dual evaluated on the Riesz covector.
  calc
    ‖s‖[G,*] = B.dualNorm hPos φ.toLinearMap :=
      B.seminormDualNorm_eq_dualNorm_toDual hPos s
    _ = Real.sqrt (φ (B.dualPreimage hPos φ.toLinearMap)) :=
      B.dualNorm_apply_strongDual hSymm hPos φ
    _ = Real.sqrt (inner ℝ s (G.1⁻¹.toEuclideanLin s)) := by
      change Real.sqrt (φ ((matrixBilin G.1).dualPreimage
        (matrixToBilinForm_posDef_of_posDef G.1 G.2) φ.toLinearMap)) = _
      rw [matrixBilinDualPreimage_eq_inv_toEuclideanLin G s]
      simp only [φ, InnerProductSpace.toDual_apply_apply]

/-- The squared dual norm induced by a positive-definite matrix `G` is the quadratic form
of `G⁻¹` under the Euclidean pairing. -/
theorem positiveDefMatrixNorm_dualNorm_sq_eq_inner_inv
    (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef}) (s : EuclideanSpace ℝ (Fin n)) :
    ‖s‖[G,*] ^ 2 = inner ℝ s (G.1⁻¹.toEuclideanLin s) := by
  rw [positiveDefMatrixNorm_dualNorm_eq_sqrt_inner_inv]
  apply Real.sq_sqrt
  rw [Matrix.inner_toEuclideanLin_eq_dotProduct_mulVec]
  simpa only [star_trivial] using G.2.inv.posSemidef.dotProduct_mulVec_nonneg s.ofLp

end
