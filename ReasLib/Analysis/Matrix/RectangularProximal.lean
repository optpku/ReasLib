/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.RectangularFrobenius
public import ReasLib.Analysis.Matrix.SingularValueConvexity
public import ReasLib.Optimization.Proximal.Defs
import ReasLib.Optimization.Proximal.Existence

/-!
# Proximal sets for functions of singular values

For a closed convex function of the singular-value profile that is
invariant under sign changes and permutations, the proximal set of
its matrix lift can be computed in Euclidean profile coordinates.
Evaluate the vector proximal set at the ordered singular values of
the input matrix, then reconstruct each result as a rectangular
diagonal matrix in the input's singular vector bases. A singleton
vector proximal set gives a singleton matrix proximal set.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 7.
-/

public section

open Matrix
open scoped Matrix Matrix.Norms.Frobenius

variable {m n : ℕ}

/-- The Euclidean pullback `y ↦ f y.ofLp` is proper, closed, and convex. -/
private lemma euclidean_pullback_proper_closed_convex
    (f : (Fin (min m n) → ℝ) → EReal) (hf_symm : Function.IsAbsolutelyPermutationSymmetric f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f) :
    IsProperExtendedRealFunction (fun y : EuclideanSpace ℝ (Fin (min m n)) ↦ f y.ofLp) ∧
      LowerSemicontinuous (fun y : EuclideanSpace ℝ (Fin (min m n)) ↦ f y.ofLp) ∧
      is_convex_function (fun y : EuclideanSpace ℝ (Fin (min m n)) ↦ f y.ofLp) := by
  let hproper : IsProperExtendedRealFunction f :=
    ⟨hf_symm.ne_bot, hf_symm.effective_domain_nonempty⟩
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro y
      exact hproper.ne_bot y.ofLp
    · rcases hproper.effective_domain_nonempty with ⟨x, hx⟩
      refine ⟨WithLp.toLp (p := (2 : ENNReal)) x, ?_⟩
      simpa using hx
  · -- Closedness is preserved by continuous precomposition along `ofLp`.
    simpa using! hf_closed.comp
      (PiLp.continuous_ofLp (p := (2 : ENNReal)) (β := fun _ : Fin (min m n) ↦ ℝ))
  · -- Convexity is preserved by the affine pullback `y ↦ y.ofLp`.
    simpa using
      is_convex_function_precompose_affineMap hf_convex
        ((WithLp.linearEquiv (2 : ENNReal) ℝ (Fin (min m n) → ℝ)).toAffineMap)

/-- Orthogonal transport normalizes the matrix spectral proximal
objective to the rectangular diagonal basis. -/
lemma proximal_objective_matrixSpectralLift_orthogonal_rectangular_eq
    (f : (Fin (min m n) → ℝ) → EReal)
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ)
    (d : Fin (min m n) → ℝ) (Z : Matrix (Fin m) (Fin n) ℝ) :
    proximal_objective (f ∘ singular_value_function) (Matrix.orthogonalRectangularDiagonal U V d) Z =
      proximal_objective (f ∘ singular_value_function) (Matrix.rectangularDiagonal d)
        (((U : Matrix (Fin m) (Fin m) ℝ)ᵀ) * Z * (V : Matrix (Fin n) (Fin n) ℝ)) := by
  have hsub :
      (((U : Matrix (Fin m) (Fin m) ℝ)ᵀ) * Z * (V : Matrix (Fin n) (Fin n) ℝ)) - Matrix.rectangularDiagonal d =
        ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ) * (Z - Matrix.orthogonalRectangularDiagonal U V d) * (V : Matrix (Fin n) (Fin n) ℝ) := by
    -- The orthogonal conjugation sends the base matrix back to the diagonal model, so the whole
    -- difference transports linearly under the same left/right action.
    calc
      (((U : Matrix (Fin m) (Fin m) ℝ)ᵀ) * Z * (V : Matrix (Fin n) (Fin n) ℝ)) - Matrix.rectangularDiagonal d
          = (((U : Matrix (Fin m) (Fin m) ℝ)ᵀ) * Z * (V : Matrix (Fin n) (Fin n) ℝ)) -
              (((U : Matrix (Fin m) (Fin m) ℝ)ᵀ) * Matrix.orthogonalRectangularDiagonal U V d * (V : Matrix (Fin n) (Fin n) ℝ)) := by
                rw [Matrix.orthogonalRectangularDiagonal_cancel]
      _ = (((U : Matrix (Fin m) (Fin m) ℝ)ᵀ) * Z - ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ) * Matrix.orthogonalRectangularDiagonal U V d) * (V : Matrix (Fin n) (Fin n) ℝ) := by
            exact
              (Matrix.sub_mul (((U : Matrix (Fin m) (Fin m) ℝ)ᵀ) * Z) (((U : Matrix (Fin m) (Fin m) ℝ)ᵀ) * Matrix.orthogonalRectangularDiagonal U V d)
                (V : Matrix (Fin n) (Fin n) ℝ)).symm
      _ = ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ) * (Z - Matrix.orthogonalRectangularDiagonal U V d) * (V : Matrix (Fin n) (Fin n) ℝ) := by
            exact congrArg (fun M : Matrix (Fin m) (Fin n) ℝ ↦ M * (V : Matrix (Fin n) (Fin n) ℝ))
              (Matrix.mul_sub ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ) Z (Matrix.orthogonalRectangularDiagonal U V d)).symm
  have hnorm :
      ‖((U : Matrix (Fin m) (Fin m) ℝ)ᵀ * Z * (V : Matrix (Fin n) (Fin n) ℝ)) - Matrix.rectangularDiagonal d‖ =
        ‖Z - Matrix.orthogonalRectangularDiagonal U V d‖ := by
    rw [hsub,
      Matrix.frobenius_norm_orthogonal_transport U V
        (Z - Matrix.orthogonalRectangularDiagonal U V d)]
  -- Rewrite both the spectral term and the quadratic penalty through the orthogonal transport.
  rw [proximal_objective_apply, proximal_objective_apply,
    Function.comp_apply, Function.comp_apply,
    Matrix.singularValues_orthogonal_transport U V Z, hnorm]

/-- Proximal membership is invariant under orthogonal transport to the
rectangular diagonal basis. -/
lemma mem_prox_matrixSpectralLift_orthogonal_rectangular_iff
    (f : (Fin (min m n) → ℝ) → EReal)
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ)
    (d : Fin (min m n) → ℝ) (Z : Matrix (Fin m) (Fin n) ℝ) :
    Z ∈ prox[f ∘ singular_value_function] (Matrix.orthogonalRectangularDiagonal U V d) ↔
      (((U : Matrix (Fin m) (Fin m) ℝ)ᵀ) * Z * (V : Matrix (Fin n) (Fin n) ℝ)) ∈
        prox[f ∘ singular_value_function] (Matrix.rectangularDiagonal d) := by
  have hUtU : (U : Matrix (Fin m) (Fin m) ℝ)ᵀ * (U : Matrix (Fin m) (Fin m) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).1 U.2
  have hVtV : (V : Matrix (Fin n) (Fin n) ℝ)ᵀ * (V : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 V.2
  rw [mem_proximal_mapping_iff, mem_proximal_mapping_iff, isMinOn_univ_iff, isMinOn_univ_iff]
  constructor
  · intro h W
    have hcomp := h ((U : Matrix (Fin m) (Fin m) ℝ) * W * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ)
    have hback :
        ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ) * (((U : Matrix (Fin m) (Fin m) ℝ) * W * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ)) * (V : Matrix (Fin n) (Fin n) ℝ) = W := by
      calc
        ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ) * (((U : Matrix (Fin m) (Fin m) ℝ) * W * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ)) * (V : Matrix (Fin n) (Fin n) ℝ)
            = (((U : Matrix (Fin m) (Fin m) ℝ)ᵀ) * (((U : Matrix (Fin m) (Fin m) ℝ) * W * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ) * (V : Matrix (Fin n) (Fin n) ℝ))) := by
                simpa using
                  Matrix.mul_assoc ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ) (((U : Matrix (Fin m) (Fin m) ℝ) * W * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ)) (V : Matrix (Fin n) (Fin n) ℝ)
        _ = ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ) * ((U : Matrix (Fin m) (Fin m) ℝ) * W * ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ * (V : Matrix (Fin n) (Fin n) ℝ))) := by
              simpa [mul_assoc] using
                congrArg (fun M : Matrix (Fin m) (Fin n) ℝ ↦ (U : Matrix (Fin m) (Fin m) ℝ)ᵀ * M)
                  (Matrix.mul_assoc ((U : Matrix (Fin m) (Fin m) ℝ) * W) (V : Matrix (Fin n) (Fin n) ℝ)ᵀ (V : Matrix (Fin n) (Fin n) ℝ))
        _ = ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ) * ((U : Matrix (Fin m) (Fin m) ℝ) * (W * ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ * (V : Matrix (Fin n) (Fin n) ℝ)))) := by
              simpa [mul_assoc] using
                congrArg (fun M : Matrix (Fin m) (Fin n) ℝ ↦ (U : Matrix (Fin m) (Fin m) ℝ)ᵀ * M)
                  (Matrix.mul_assoc (U : Matrix (Fin m) (Fin m) ℝ) W ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ * (V : Matrix (Fin n) (Fin n) ℝ)))
        _ = (((U : Matrix (Fin m) (Fin m) ℝ)ᵀ) * (U : Matrix (Fin m) (Fin m) ℝ)) * (W * ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ * (V : Matrix (Fin n) (Fin n) ℝ))) := by
              exact (Matrix.mul_assoc ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ) (U : Matrix (Fin m) (Fin m) ℝ) (W * ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ * (V : Matrix (Fin n) (Fin n) ℝ)))).symm
        _ = (((U : Matrix (Fin m) (Fin m) ℝ)ᵀ) * (U : Matrix (Fin m) (Fin m) ℝ)) * W * ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ * (V : Matrix (Fin n) (Fin n) ℝ)) := by
              exact (Matrix.mul_assoc (((U : Matrix (Fin m) (Fin m) ℝ)ᵀ) * (U : Matrix (Fin m) (Fin m) ℝ)) W
                ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ * (V : Matrix (Fin n) (Fin n) ℝ))).symm
        _ = W := by
              simp [hUtU, hVtV]
    -- Compare the transported proximal objective against the inverse-changed competitor.
    calc
      proximal_objective (f ∘ singular_value_function) (Matrix.rectangularDiagonal d)
          (((U : Matrix (Fin m) (Fin m) ℝ)ᵀ) * Z * (V : Matrix (Fin n) (Fin n) ℝ))
          = proximal_objective (f ∘ singular_value_function)
              (Matrix.orthogonalRectangularDiagonal U V d) Z := by
                symm
                exact proximal_objective_matrixSpectralLift_orthogonal_rectangular_eq f U V d Z
      _ ≤ proximal_objective (f ∘ singular_value_function)
            (Matrix.orthogonalRectangularDiagonal U V d) ((U : Matrix (Fin m) (Fin m) ℝ) * W * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ) := hcomp
      _ = proximal_objective (f ∘ singular_value_function) (Matrix.rectangularDiagonal d) W := by
            rw [proximal_objective_matrixSpectralLift_orthogonal_rectangular_eq f U V d
              ((U : Matrix (Fin m) (Fin m) ℝ) * W * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ), hback]
  · intro h W
    have hcomp := h (((U : Matrix (Fin m) (Fin m) ℝ)ᵀ) * W * (V : Matrix (Fin n) (Fin n) ℝ))
    -- Use the same objective normalization in the forward orthogonal change of variables.
    calc
      proximal_objective (f ∘ singular_value_function)
          (Matrix.orthogonalRectangularDiagonal U V d) Z
          = proximal_objective (f ∘ singular_value_function) (Matrix.rectangularDiagonal d)
              (((U : Matrix (Fin m) (Fin m) ℝ)ᵀ) * Z * (V : Matrix (Fin n) (Fin n) ℝ)) := by
                exact proximal_objective_matrixSpectralLift_orthogonal_rectangular_eq f U V d Z
      _ ≤ proximal_objective (f ∘ singular_value_function) (Matrix.rectangularDiagonal d)
            (((U : Matrix (Fin m) (Fin m) ℝ)ᵀ) * W * (V : Matrix (Fin n) (Fin n) ℝ)) := hcomp
      _ = proximal_objective (f ∘ singular_value_function)
            (Matrix.orthogonalRectangularDiagonal U V d) W := by
            exact
              (proximal_objective_matrixSpectralLift_orthogonal_rectangular_eq f U V d W).symm

/-- Every proximal point at a rectangular diagonal base matrix is itself a
rectangular diagonal matrix. -/
lemma rectangular_basis_prox_is_rectangularDiagonal
    (f : (Fin (min m n) → ℝ) → EReal)
    (hf_symm : Function.IsAbsolutelyPermutationSymmetric f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f)
    (d : Fin (min m n) → ℝ) {W : Matrix (Fin m) (Fin n) ℝ}
    (hW : W ∈ prox[f ∘ singular_value_function] (Matrix.rectangularDiagonal d)) :
    ∃ w : Fin (min m n) → ℝ, W = Matrix.rectangularDiagonal w := by
  have hclosedconv :=
    matrixSpectralLift_proper_closed_convex f hf_symm hf_closed hf_convex
  rcases prox_eq_singleton_of_proper_closed_convex
      (f ∘ singular_value_function) hclosedconv.1 hclosedconv.2.1 hclosedconv.2.2
      (Matrix.rectangularDiagonal d) with ⟨W0, hsingleton⟩
  have hWeq : W = W0 := by
    have hmem := hW
    rw [hsingleton] at hmem
    exact Set.mem_singleton_iff.mp hmem
  have hfix :
      ∀ i : Fin (min m n),
        ((rowCoordinateSignFlip (m := m) (n := n) i : Matrix (Fin m) (Fin m) ℝ) * W *
          ((columnCoordinateSignFlip (m := m) (n := n) i : Matrix (Fin n) (Fin n) ℝ)ᵀ)) = W := by
    intro i
    have hrow :
        ((rowCoordinateSignFlip (m := m) (n := n) i : Matrix (Fin m) (Fin m) ℝ)ᵀ) *
            (rowCoordinateSignFlip (m := m) (n := n) i : Matrix (Fin m) (Fin m) ℝ) = 1 :=
      (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).1 (rowCoordinateSignFlip (m := m) (n := n) i).2
    have hcol :
        ((columnCoordinateSignFlip (m := m) (n := n) i : Matrix (Fin n) (Fin n) ℝ)ᵀ) *
            (columnCoordinateSignFlip (m := m) (n := n) i : Matrix (Fin n) (Fin n) ℝ) = 1 :=
      (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1
        (columnCoordinateSignFlip (m := m) (n := n) i).2
    have hflip_mem :
        ((rowCoordinateSignFlip (m := m) (n := n) i : Matrix (Fin m) (Fin m) ℝ) * W *
          ((columnCoordinateSignFlip (m := m) (n := n) i : Matrix (Fin n) (Fin n) ℝ)ᵀ)) ∈
          prox[f ∘ singular_value_function] (Matrix.rectangularDiagonal d) := by
      have hflip_mem' :
          ((rowCoordinateSignFlip (m := m) (n := n) i : Matrix (Fin m) (Fin m) ℝ) * W *
            ((columnCoordinateSignFlip (m := m) (n := n) i : Matrix (Fin n) (Fin n) ℝ)ᵀ)) ∈
            prox[f ∘ singular_value_function]
              (Matrix.orthogonalRectangularDiagonal
                (rowCoordinateSignFlip (m := m) (n := n) i)
                (columnCoordinateSignFlip (m := m) (n := n) i) d) := by
        refine (mem_prox_matrixSpectralLift_orthogonal_rectangular_iff f
            (rowCoordinateSignFlip (m := m) (n := n) i)
            (columnCoordinateSignFlip (m := m) (n := n) i) d _).2 ?_
        have hback :
            ((rowCoordinateSignFlip (m := m) (n := n) i : Matrix (Fin m) (Fin m) ℝ)ᵀ) *
                (((rowCoordinateSignFlip (m := m) (n := n) i : Matrix (Fin m) (Fin m) ℝ) * W *
                  ((columnCoordinateSignFlip (m := m) (n := n) i : Matrix (Fin n) (Fin n) ℝ)ᵀ))) *
                (columnCoordinateSignFlip (m := m) (n := n) i : Matrix (Fin n) (Fin n) ℝ) = W := by
          let R : Matrix (Fin m) (Fin m) ℝ := rowCoordinateSignFlip (m := m) (n := n) i
          let C : Matrix (Fin n) (Fin n) ℝ := columnCoordinateSignFlip (m := m) (n := n) i
          calc
            Rᵀ * (R * W * Cᵀ) * C = (Rᵀ * (R * W * Cᵀ)) * C := by
              rfl
            _ = Rᵀ * ((R * W * Cᵀ) * C) := by
                  simpa using Matrix.mul_assoc Rᵀ (R * W * Cᵀ) C
            _ = Rᵀ * (R * W * (Cᵀ * C)) := by
                  simpa [mul_assoc] using
                    congrArg (fun M : Matrix (Fin m) (Fin n) ℝ ↦ Rᵀ * M)
                      (Matrix.mul_assoc (R * W) Cᵀ C)
            _ = Rᵀ * (R * (W * (Cᵀ * C))) := by
                  simpa [mul_assoc] using
                    congrArg (fun M : Matrix (Fin m) (Fin n) ℝ ↦ Rᵀ * M)
                      (Matrix.mul_assoc R W (Cᵀ * C))
            _ = (Rᵀ * R) * (W * (Cᵀ * C)) := by
                  exact (Matrix.mul_assoc Rᵀ R (W * (Cᵀ * C))).symm
            _ = (Rᵀ * R) * W * (Cᵀ * C) := by
                  exact (Matrix.mul_assoc (Rᵀ * R) W (Cᵀ * C)).symm
            _ = W := by
                  simp [hrow, hcol, R, C]
        simpa [hback] using hW
      rw [pairedCoordinateSignFlip_fixes_rectangularDiagonal i d] at hflip_mem'
      exact hflip_mem'
    have hflip_mem_singleton := hflip_mem
    rw [hsingleton] at hflip_mem_singleton
    exact (Set.mem_singleton_iff.mp hflip_mem_singleton).trans hWeq.symm
  exact eq_rectangularDiagonal_of_fixed_by_pairedCoordinateSignFlip W hfix

/-- A rectangular diagonal proximal point in the matrix problem induces
the corresponding Euclidean proximal point of the vector profile. -/
lemma rectangularDiagonal_mem_prox_euclidean_of_mem_prox_matrixSpectralLift
    (f : (Fin (min m n) → ℝ) → EReal)
    (hf_symm : Function.IsAbsolutelyPermutationSymmetric f)
    (d w : Fin (min m n) → ℝ)
    (hdiag :
      Matrix.rectangularDiagonal w ∈ prox[f ∘ singular_value_function] (Matrix.rectangularDiagonal d)) :
    WithLp.toLp (p := (2 : ENNReal)) w ∈
      prox[fun y : EuclideanSpace ℝ (Fin (min m n)) ↦ f y.ofLp]
        (WithLp.toLp (p := (2 : ENNReal)) d) := by
  rw [mem_proximal_mapping_iff, isMinOn_univ_iff]
  rw [mem_proximal_mapping_iff, isMinOn_univ_iff] at hdiag
  intro y
  have hcmp := hdiag (Matrix.rectangularDiagonal y.ofLp)
  have hw_pull : (f ∘ singular_value_function) (Matrix.rectangularDiagonal w) = f w := by
    simpa only [Function.comp_apply] using
      absolutely_symmetric_rectangular_diagonal_pullback_eq (m := m) (n := n) f hf_symm w
  have hy_pull : (f ∘ singular_value_function) (Matrix.rectangularDiagonal y.ofLp) = f y.ofLp := by
    simpa only [Function.comp_apply] using
      absolutely_symmetric_rectangular_diagonal_pullback_eq (m := m) (n := n) f hf_symm y.ofLp
  -- Restrict the ambient minimizing inequality to rectangular diagonal competitors and rewrite the
  -- spectral and quadratic terms through the diagonal model.
  rw [proximal_objective_apply, proximal_objective_apply, hw_pull, hy_pull,
    Matrix.frobenius_norm_rectangularDiagonal_sub w d,
    Matrix.frobenius_norm_rectangularDiagonal_sub y.ofLp d] at hcmp
  simpa only [proximal_objective_apply, WithLp.toLp_ofLp, WithLp.ofLp_toLp, ← WithLp.toLp_sub]
    using hcmp

-- Proof sketch: conjugate the proximal objective for `f ∘ singular_value_function` by the fixed
-- left and right orthogonal factors `U` and `V`. Absolute permutation symmetry makes the spectral
-- term depend only on the singular-value vector, while Frobenius-norm invariance turns the matrix
-- minimization problem into the vector-side proximal problem at `singular_value_function X`.
/-- If `f : ℝ^(min(m,n)) → (-∞, ∞]` is absolutely permutation symmetric, closed, and
convex, and if
`X = U * Matrix.rectangularDiagonal (singular_value_function X) * Vᵀ`, then the proximal set of the
matrix spectral lift `f ∘ singular_value_function` at `X` is the orthogonal image of the Euclidean
vector proximal set of `f` at `σ(X) = singular_value_function X`. The vector-side proximal problem
is stated on `EuclideanSpace ℝ (Fin (min m n))`, matching the Frobenius geometry of rectangular
diagonal matrices. -/
theorem prox_matrixSpectralLift_eq_image_orthogonalRectangularDiagonalMap
    (f : (Fin (min m n) → ℝ) → EReal) (hf_symm : Function.IsAbsolutelyPermutationSymmetric f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f)
    (X : Matrix (Fin m) (Fin n) ℝ) (U : Matrix.orthogonalGroup (Fin m) ℝ)
    (V : Matrix.orthogonalGroup (Fin n) ℝ)
    (hsvd : X = Matrix.orthogonalRectangularDiagonal U V (singular_value_function X)) :
    prox[f ∘ singular_value_function] X =
      orthogonalRectangularDiagonalMapEuclidean U V ''
        prox[fun y : EuclideanSpace ℝ (Fin (min m n)) ↦ f y.ofLp]
          (WithLp.toLp (p := (2 : ENNReal)) (singular_value_function X)) := by
  let σ : Fin (min m n) → ℝ := singular_value_function X
  let σLp : EuclideanSpace ℝ (Fin (min m n)) := WithLp.toLp (p := (2 : ENNReal)) σ
  have hclosedconv :=
    matrixSpectralLift_proper_closed_convex f hf_symm hf_closed hf_convex
  rcases prox_eq_singleton_of_proper_closed_convex
      (f ∘ singular_value_function) hclosedconv.1 hclosedconv.2.1 hclosedconv.2.2 X with
      ⟨Y0, hsingleton⟩
  have hpullback := euclidean_pullback_proper_closed_convex f hf_symm hf_closed hf_convex
  rcases prox_eq_singleton_of_proper_closed_convex
      (fun y : EuclideanSpace ℝ (Fin (min m n)) ↦ f y.ofLp)
      hpullback.1 hpullback.2.1 hpullback.2.2 σLp with ⟨x0, hvecsingleton⟩
  have hY0_mem : Y0 ∈ prox[f ∘ singular_value_function] X := by
    simp [hsingleton]
  have hdiag_mem :
      ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ * Y0 * (V : Matrix (Fin n) (Fin n) ℝ)) ∈
        prox[f ∘ singular_value_function] (Matrix.rectangularDiagonal σ) := by
    have hbase :
        Y0 ∈ prox[f ∘ singular_value_function] (Matrix.orthogonalRectangularDiagonal U V σ) := by
      change Y0 ∈ prox[f ∘ singular_value_function]
        (Matrix.orthogonalRectangularDiagonal U V (singular_value_function X))
      exact hsvd ▸ hY0_mem
    exact (mem_prox_matrixSpectralLift_orthogonal_rectangular_iff f U V σ Y0).1 hbase
  rcases rectangular_basis_prox_is_rectangularDiagonal f hf_symm hf_closed hf_convex σ hdiag_mem with
    ⟨w, hwdiag⟩
  have hdiag_mem' :
      Matrix.rectangularDiagonal w ∈ prox[f ∘ singular_value_function] (Matrix.rectangularDiagonal σ) := by
    simpa [hwdiag] using hdiag_mem
  have hw_euclidean :
      WithLp.toLp (p := (2 : ENNReal)) w ∈
        prox[fun y : EuclideanSpace ℝ (Fin (min m n)) ↦ f y.ofLp] σLp :=
    rectangularDiagonal_mem_prox_euclidean_of_mem_prox_matrixSpectralLift f hf_symm σ w hdiag_mem'
  have hw_eq_x0 : WithLp.toLp (p := (2 : ENNReal)) w = x0 := by
    have hmem : WithLp.toLp (p := (2 : ENNReal)) w ∈ ({x0} : Set (EuclideanSpace ℝ (Fin (min m n)))) := by
      simpa [hvecsingleton, σLp] using hw_euclidean
    simpa using hmem
  have hx0_ofLp : x0.ofLp = w := by
    simpa using (congrArg (fun y : EuclideanSpace ℝ (Fin (min m n)) ↦ y.ofLp) hw_eq_x0).symm
  have hUUt : (U : Matrix (Fin m) (Fin m) ℝ) * (U : Matrix (Fin m) (Fin m) ℝ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (A := (U : Matrix (Fin m) (Fin m) ℝ)) (R := ℝ)).1 U.2
  have hVUt : (V : Matrix (Fin n) (Fin n) ℝ) * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (A := (V : Matrix (Fin n) (Fin n) ℝ)) (R := ℝ)).1 V.2
  have hY0_eq :
      Y0 = orthogonalRectangularDiagonalMapEuclidean U V x0 := by
    -- Reinsert the left/right orthogonal factors around the transported diagonal proximal point.
    calc
      Y0 = (((U : Matrix (Fin m) (Fin m) ℝ) * (U : Matrix (Fin m) (Fin m) ℝ)ᵀ) * Y0) * ((V : Matrix (Fin n) (Fin n) ℝ) * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by
            simp [hUUt, hVUt]
      _ = ((((U : Matrix (Fin m) (Fin m) ℝ) * (U : Matrix (Fin m) (Fin m) ℝ)ᵀ) * Y0) * (V : Matrix (Fin n) (Fin n) ℝ)) * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
            exact (Matrix.mul_assoc (((U : Matrix (Fin m) (Fin m) ℝ) * (U : Matrix (Fin m) (Fin m) ℝ)ᵀ) * Y0) (V : Matrix (Fin n) (Fin n) ℝ) ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ)).symm
      _ = (((U : Matrix (Fin m) (Fin m) ℝ) * ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ * Y0)) * (V : Matrix (Fin n) (Fin n) ℝ)) * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
            exact congrArg (fun M : Matrix (Fin m) (Fin n) ℝ ↦ M * (V : Matrix (Fin n) (Fin n) ℝ) * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ)
              (Matrix.mul_assoc (U : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin m) (Fin m) ℝ)ᵀ Y0)
      _ = ((U : Matrix (Fin m) (Fin m) ℝ) * (((U : Matrix (Fin m) (Fin m) ℝ)ᵀ * Y0) * (V : Matrix (Fin n) (Fin n) ℝ))) * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
            exact congrArg (fun M : Matrix (Fin m) (Fin n) ℝ ↦ M * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ)
              (Matrix.mul_assoc (U : Matrix (Fin m) (Fin m) ℝ) ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ * Y0) (V : Matrix (Fin n) (Fin n) ℝ))
      _ = (U : Matrix (Fin m) (Fin m) ℝ) * ((((U : Matrix (Fin m) (Fin m) ℝ)ᵀ * Y0) * (V : Matrix (Fin n) (Fin n) ℝ)) * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by
            exact Matrix.mul_assoc (U : Matrix (Fin m) (Fin m) ℝ) (((U : Matrix (Fin m) (Fin m) ℝ)ᵀ * Y0) * (V : Matrix (Fin n) (Fin n) ℝ)) ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ)
      _ = (U : Matrix (Fin m) (Fin m) ℝ) * (((U : Matrix (Fin m) (Fin m) ℝ)ᵀ * Y0 * (V : Matrix (Fin n) (Fin n) ℝ)) * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by
            rfl
      _ = (U : Matrix (Fin m) (Fin m) ℝ) * Matrix.rectangularDiagonal w * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
            rw [hwdiag]
            exact (Matrix.mul_assoc (U : Matrix (Fin m) (Fin m) ℝ) (Matrix.rectangularDiagonal w) ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ)).symm
      _ = orthogonalRectangularDiagonalMapEuclidean U V x0 := by
            simp [orthogonalRectangularDiagonalMapEuclidean, Matrix.orthogonalRectangularDiagonal_apply,
              hx0_ofLp]
  -- Both the matrix-side and vector-side proximal sets are now identified as singletons.
  calc
    prox[f ∘ singular_value_function] X = {Y0} := hsingleton
    _ = {orthogonalRectangularDiagonalMapEuclidean U V x0} := by rw [hY0_eq]
    _ = orthogonalRectangularDiagonalMapEuclidean U V ''
          prox[fun y : EuclideanSpace ℝ (Fin (min m n)) ↦ f y.ofLp] σLp := by
            rw [hvecsingleton, Set.image_singleton]

-- Proof sketch: apply
-- `prox_matrixSpectralLift_eq_image_orthogonalRectangularDiagonalMap` and rewrite the image of
-- the singleton set `{x}` under `orthogonalRectangularDiagonalMapEuclidean U V`.
/-- If the Euclidean vector proximal set of `f` at the singular-value vector of `X` is the singleton
`{x}`, then the proximal set of the matrix spectral lift at `X` is the singleton
`{U * Matrix.rectangularDiagonal x.ofLp * Vᵀ}`. -/
theorem prox_matrixSpectralLift_eq_singleton_orthogonalRectangularDiagonalMap
    {f : (Fin (min m n) → ℝ) → EReal} (hf_symm : Function.IsAbsolutelyPermutationSymmetric f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f)
    {X : Matrix (Fin m) (Fin n) ℝ} {U : Matrix.orthogonalGroup (Fin m) ℝ}
    {V : Matrix.orthogonalGroup (Fin n) ℝ}
    (hsvd : X = Matrix.orthogonalRectangularDiagonal U V (singular_value_function X))
    {x : EuclideanSpace ℝ (Fin (min m n))}
    (hprox : prox[fun y : EuclideanSpace ℝ (Fin (min m n)) ↦ f y.ofLp]
        (WithLp.toLp (p := (2 : ENNReal)) (singular_value_function X)) = {x}) :
    prox[f ∘ singular_value_function] X = {orthogonalRectangularDiagonalMapEuclidean U V x} := by
  -- Rewrite the matrix proximal set via the main image formula and collapse the singleton image.
  rw [prox_matrixSpectralLift_eq_image_orthogonalRectangularDiagonalMap f hf_symm hf_closed
    hf_convex X U V hsvd, hprox, Set.image_singleton]
