/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
-/

module

public import ReasLib.Analysis.Convex.Conjugate
public import ReasLib.Analysis.Convex.Function
public import ReasLib.Analysis.FunctionSymmetry.SymmetricFunction
public import ReasLib.LinearAlgebra.Matrix.OrthogonalGroup
public import Mathlib.LinearAlgebra.Matrix.Dual
public import ReasLib.Analysis.FunctionSymmetry.AbsoluteSymmetry
import ReasLib.Analysis.FunctionSymmetry.PermutationSymmetry
import ReasLib.Analysis.Convex.Conjugate.Proper

/-!
# Orthogonal symmetry of Fenchel conjugates

On a finite real coordinate space, precomposing a function by an
orthogonal matrix acts by the same matrix on the conjugate variable,
using the dot product to identify the dual. Consequently, invariance
under a family of orthogonal matrices passes to the conjugate. In
particular, conjugation preserves absolute permutation symmetry for
convex functions.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 7.
-/

@[expose] public section

open scoped Matrix

universe u

noncomputable section

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

namespace conjugate_function

/-- Orthogonal precomposition preserves the range of the conjugate integrand after transporting
the dual coordinate vector by the same orthogonal matrix. -/
private lemma conjugate_integrand_range_precompose_orthogonal_eq
    (A : Matrix.orthogonalGroup ι ℝ) (f : (ι → ℝ) → EReal)
    (y : ι → ℝ) :
    Set.range
        (fun x : ι → ℝ ↦
          (((dotProductEquiv ℝ ι y) x : ℝ) : EReal) - f (A • x)) =
      Set.range
        (fun z : ι → ℝ ↦
          (((dotProductEquiv ℝ ι (A • y)) z : ℝ) : EReal) - f z) := by
  ext u
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨A • x, ?_⟩
    simp only
    have hAx : A • x = (A : Matrix ι ι ℝ).mulVec x := rfl
    -- The transpose is the inverse action for the change of variables.
    have hx :
        ((A : Matrix ι ι ℝ).transpose).mulVec (A • x) = x := by
      rw [hAx]
      exact Matrix.orthogonalGroup.transpose_mulVec_mulVec A x
    have hdot :
        (((dotProductEquiv ℝ ι y)
            (((A : Matrix ι ι ℝ).transpose).mulVec (A • x)) : ℝ) :
            EReal) =
          (((dotProductEquiv ℝ ι (A • y)) (A • x) : ℝ) : EReal) := by
      exact congrArg (fun t : ℝ ↦ (t : EReal))
        ((Matrix.dotProduct_transpose_mulVec (A : Matrix ι ι ℝ) y (A • x)).trans
          (dotProduct_comm _ _))
    -- Rewrite the transformed pairing back to the original point `x`.
    rw [← hdot, hx]
  · rintro ⟨z, rfl⟩
    refine ⟨((A : Matrix ι ι ℝ).transpose).mulVec z, ?_⟩
    simp only
    have hz : A • (A : Matrix ι ι ℝ).transpose.mulVec z = z := by
      change (A : Matrix ι ι ℝ).mulVec
          (((A : Matrix ι ι ℝ).transpose).mulVec z) = z
      exact Matrix.orthogonalGroup.mulVec_transpose_mulVec A z
    have hdot :
        (((dotProductEquiv ℝ ι y)
            ((A : Matrix ι ι ℝ).transpose.mulVec z) : ℝ) : EReal) =
          (((dotProductEquiv ℝ ι (A • y)) z : ℝ) : EReal) := by
      exact congrArg (fun t : ℝ ↦ (t : EReal))
        ((Matrix.dotProduct_transpose_mulVec (A : Matrix ι ι ℝ) y z).trans
          (dotProduct_comm _ _))
    -- The transpose-preimage reproduces the target integrand exactly.
    rw [hdot, hz]

/-- Precomposing an arbitrary extended-real-valued function by a real orthogonal matrix
transports its Fenchel conjugate coordinate by the same matrix. -/
theorem precompose_orthogonal_eq
    (A : Matrix.orthogonalGroup ι ℝ) (f : (ι → ℝ) → EReal)
    (y : ι → ℝ) :
    conjugate_function (fun x : ι → ℝ ↦ f (A • x))
        (dotProductEquiv ℝ ι y) =
      conjugate_function f (dotProductEquiv ℝ ι (A • y)) := by
  -- Unfold the conjugate and replace the defining range by the orthogonal change of variables.
  rw [conjugate_function_apply, conjugate_function_apply,
    conjugate_integrand_range_precompose_orthogonal_eq]

end conjugate_function

/-- If a function on a finite real coordinate space is symmetric with respect to a family of
orthogonal matrices, its Fenchel conjugate, viewed through `dotProductEquiv`, is invariant under
every matrix in that family. -/
theorem conjugate_function_eq_conjugate_function_orthogonal_mulVec
    (𝒜 : Set (Matrix.orthogonalGroup ι ℝ)) (f : (ι → ℝ) → EReal)
    (hf : IsSymmetricFunction 𝒜 f) :
    ∀ A : Matrix.orthogonalGroup ι ℝ, A ∈ 𝒜 →
      ∀ y : ι → ℝ,
        conjugate_function f (dotProductEquiv ℝ ι (A • y)) =
          conjugate_function f (dotProductEquiv ℝ ι y) := by
  intro A hA y
  have hpre : (fun x : ι → ℝ ↦ f (A • x)) = f := by
    -- Symmetry identifies the orthogonal precomposition of `f` with `f` itself.
    ext x
    exact hf.map_smul A hA x
  calc
    conjugate_function f (dotProductEquiv ℝ ι (A • y)) =
        conjugate_function (fun x : ι → ℝ ↦ f (A • x))
          (dotProductEquiv ℝ ι y) := by
          symm
          exact conjugate_function.precompose_orthogonal_eq A f y
    _ = conjugate_function f (dotProductEquiv ℝ ι y) := by
          rw [hpre]

/-- The diagonal matrix of the sign pattern is orthogonal. -/
private noncomputable def signDiagonalOrthogonal {n : ℕ}
    (x : Fin n → ℝ) : Matrix.orthogonalGroup (Fin n) ℝ := by
  let s : Fin n → ℝ := sign_pattern x
  have hsq : ∀ i : Fin n, s i * s i = 1 := by
    intro i
    by_cases hxi : x i < 0
    · simp [s, sign_pattern, hxi]
    · simp [s, sign_pattern, hxi]
  exact Matrix.diagonalOrthogonalOfSqEqOne s hsq

/-- The sign orthogonal acts by coordinatewise multiplication. -/
private lemma signDiagonalOrthogonal_mulVec {n : ℕ}
    (x z : Fin n → ℝ) :
    (((signDiagonalOrthogonal x : Matrix.orthogonalGroup (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ)).mulVec z =
      fun i ↦ sign_pattern x i * z i := by
  -- A diagonal matrix acts coordinatewise on vectors.
  ext i
  simp [signDiagonalOrthogonal, Matrix.diagonalOrthogonalOfSqEqOne_coe, Matrix.mulVec_diagonal]

/-- If an orthogonal precomposition preserves the canonical
absolute-sorted representative `|x|↓`, then an absolutely permutation symmetric function is
invariant under that precomposition. -/
lemma precompose_eq_of_preserves_descending {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (hf : Function.IsAbsolutelyPermutationSymmetric f)
    (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (hA :
      ∀ z : Fin n → ℝ,
        Function.descendingRearrangement
            (fun i ↦
              |(((A : Matrix (Fin n) (Fin n) ℝ)).mulVec z) i|) =
          Function.descendingRearrangement (fun i ↦ |z i|)) :
    (fun z : Fin n → ℝ ↦
      f (((A : Matrix (Fin n) (Fin n) ℝ)).mulVec z)) = f := by
  ext z
  -- Replace both inputs by the same canonical representative `|z|↓`.
  calc
    f (((A : Matrix (Fin n) (Fin n) ℝ)).mulVec z) =
        f (Function.descendingRearrangement
          (fun i ↦ |(((A : Matrix (Fin n) (Fin n) ℝ)).mulVec z) i|)) :=
      hf.map_eq_abs_descendingRearrangement
        (((A : Matrix (Fin n) (Fin n) ℝ)).mulVec z)
    _ = f (Function.descendingRearrangement (fun i ↦ |z i|)) := by
          rw [hA z]
    _ = f z := (hf.map_eq_abs_descendingRearrangement z).symm

/-- Pulling the conjugate back along `dotProductEquiv` preserves absolute
permutation symmetry for a convex profile. -/
theorem conjugate_function.isAbsolutelyPermutationSymmetric {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (hf : Function.IsAbsolutelyPermutationSymmetric f)
    (hfconv : is_convex_function f) :
    Function.IsAbsolutelyPermutationSymmetric
      (fun x : Fin n → ℝ ↦
        conjugate_function f (dotProductEquiv ℝ (Fin n) x)) := by
  let hproper : IsProperExtendedRealFunction f := ⟨hf.ne_bot, hf.effective_domain_nonempty⟩
  let hconj := isProperExtendedRealFunction_conjugate_function f hproper hfconv
  refine
    { ne_bot := ?_
      effective_domain_nonempty := ?_
      map_eq_abs_descendingRearrangement := ?_ }
  · intro x
    -- Properness of the conjugate profile transports through `dotProductEquiv`.
    exact hconj.ne_bot (dotProductEquiv ℝ (Fin n) x)
  · rcases hconj.effective_domain_nonempty with ⟨y, hy⟩
    refine ⟨(dotProductEquiv ℝ (Fin n)).symm y, ?_⟩
    have hdual :
        dotProductEquiv ℝ (Fin n)
            ((dotProductEquiv ℝ (Fin n)).symm y) = y :=
      (dotProductEquiv ℝ (Fin n)).apply_symm_apply y
    -- The effective-domain witness pulls back through the linear equivalence unchanged.
    simpa [hdual] using hy
  · intro x
    let σ : Equiv.Perm (Fin n) :=
      (Tuple.sort (fun i ↦ |x i|) * Fin.revPerm).symm
    let A : Matrix.orthogonalGroup (Fin n) ℝ :=
      signDiagonalOrthogonal x * permutationOrthogonalMatrix σ
    let xdesc : Fin n → ℝ :=
      Function.descendingRearrangement (fun i ↦ |x i|)
    have hperm :
        (((permutationOrthogonalMatrix σ :
            Matrix.orthogonalGroup (Fin n) ℝ) :
            Matrix (Fin n) (Fin n) ℝ)).mulVec xdesc =
          (fun i ↦ |x i|) := by
      have hsort :
          permutationOrthogonalMatrix σ.symm • (fun i ↦ |x i|) = xdesc := by
        -- The concrete sorting permutation sends `|x|` to its decreasing rearrangement `|x|↓`.
        rw [show xdesc = Function.descendingRearrangement (fun i ↦ |x i|) by rfl]
        rw [Function.descendingRearrangement_eq_tupleSort]
        simpa [σ] using
          (descendingRearrangement_eq_sort_perm_smul (fun i ↦ |x i|))
      have hperm_smul :
          permutationOrthogonalMatrix σ • xdesc = (fun i ↦ |x i|) := by
        -- Applying the inverse permutation to the sorted profile recovers the original absolute values.
        have happly :=
          congrArg
            (fun v : Fin n → ℝ ↦ permutationOrthogonalMatrix σ • v)
            hsort
        have hσmul :
            permutationOrthogonalMatrix σ * permutationOrthogonalMatrix σ.symm =
              (1 : Matrix.orthogonalGroup (Fin n) ℝ) := by
          apply Subtype.ext
          -- The inverse permutation matrix cancels the original one inside the orthogonal group.
          change σ.permMatrix ℝ * (σ⁻¹).permMatrix ℝ = 1
          calc
            σ.permMatrix ℝ * (σ⁻¹).permMatrix ℝ =
                (σ⁻¹ * σ).permMatrix ℝ :=
              (Matrix.permMatrix_mul (R := ℝ) (σ := σ⁻¹) (τ := σ)).symm
            _ = 1 := by simp
        calc
          permutationOrthogonalMatrix σ • xdesc =
              (permutationOrthogonalMatrix σ * permutationOrthogonalMatrix σ.symm) •
                (fun i ↦ |x i|) := by
                  symm
                  simpa [smul_smul] using happly
          _ = (1 : Matrix.orthogonalGroup (Fin n) ℝ) • (fun i ↦ |x i|) := by
                rw [hσmul]
          _ = (fun i ↦ |x i|) := by
                simp
      simpa using! hperm_smul
    have hA_to_x :
        ((A : Matrix (Fin n) (Fin n) ℝ)).mulVec xdesc = x := by
      -- Unsort `|x|↓` to `|x|`, then restore the signs coordinatewise.
      calc
        ((A : Matrix (Fin n) (Fin n) ℝ)).mulVec xdesc =
            ((signDiagonalOrthogonal x :
              Matrix.orthogonalGroup (Fin n) ℝ) :
              Matrix (Fin n) (Fin n) ℝ).mulVec
                ((((permutationOrthogonalMatrix σ :
                  Matrix.orthogonalGroup (Fin n) ℝ) :
                  Matrix (Fin n) (Fin n) ℝ)).mulVec xdesc) := by
                  simp [A, Matrix.mulVec_mulVec]
        _ = ((signDiagonalOrthogonal x :
              Matrix.orthogonalGroup (Fin n) ℝ) :
              Matrix (Fin n) (Fin n) ℝ).mulVec (fun i ↦ |x i|) := by
                rw [hperm]
        _ = x := by
              ext i
              rw [signDiagonalOrthogonal_mulVec]
              exact sign_pattern_mul_abs x i
    have hA_preserves :
        ∀ z : Fin n → ℝ,
          Function.descendingRearrangement
              (fun i ↦
                |(((A : Matrix (Fin n) (Fin n) ℝ)).mulVec z) i|) =
            Function.descendingRearrangement (fun i ↦ |z i|) := by
      intro z
      have hAz :
          ∀ i,
            (((A : Matrix (Fin n) (Fin n) ℝ)).mulVec z) i =
              sign_pattern x i * z (σ i) := by
        intro i
        -- Split the action into the sign diagonal followed by the inverse sorting permutation.
        calc
          (((A : Matrix (Fin n) (Fin n) ℝ)).mulVec z) i =
              (((signDiagonalOrthogonal x :
                Matrix.orthogonalGroup (Fin n) ℝ) :
                Matrix (Fin n) (Fin n) ℝ).mulVec
                  ((((permutationOrthogonalMatrix σ :
                    Matrix.orthogonalGroup (Fin n) ℝ) :
                    Matrix (Fin n) (Fin n) ℝ)).mulVec z)) i := by
                    simp [A, Matrix.mulVec_mulVec]
          _ = sign_pattern x i *
                ((((permutationOrthogonalMatrix σ :
                  Matrix.orthogonalGroup (Fin n) ℝ) :
                  Matrix (Fin n) (Fin n) ℝ)).mulVec z) i := by
                  rw [signDiagonalOrthogonal_mulVec]
          _ = sign_pattern x i * z (σ i) := by
                calc
                  sign_pattern x i *
                      ((((permutationOrthogonalMatrix σ :
                        Matrix.orthogonalGroup (Fin n) ℝ) :
                        Matrix (Fin n) (Fin n) ℝ)).mulVec z) i =
                      sign_pattern x i * ((z ∘ σ) i) := by
                        congr 1
                        simpa [permutationOrthogonalMatrix] using
                          congrFun (Matrix.permMatrix_mulVec (R := ℝ) (σ := σ) (v := z)) i
                  _ = sign_pattern x i * z (σ i) := by
                        rfl
      have habs :
          (fun i ↦ |(((A : Matrix (Fin n) (Fin n) ℝ)).mulVec z) i|) =
            (fun i ↦ |z i|) ∘ σ := by
        ext i
        rw [hAz i, abs_mul, abs_sign_pattern]
        simp
      -- Absolute values remove the sign diagonal, and permutations preserve decreasing rearrangement.
      rw [habs]
      rw [Function.descendingRearrangement_eq_tupleSort
          (((fun i ↦ |z i|) ∘ σ))]
      rw [Function.descendingRearrangement_eq_tupleSort
          (fun i ↦ |z i|)]
      exact descendingRearrangement_comp_perm (x := fun i ↦ |z i|) σ
    have hpre :
        (fun z : Fin n → ℝ ↦
          f (((A : Matrix (Fin n) (Fin n) ℝ)).mulVec z)) = f :=
      precompose_eq_of_preserves_descending
        f hf A hA_preserves
    have hconj_transport :
        conjugate_function
            (fun z : Fin n → ℝ ↦
              f (((A : Matrix (Fin n) (Fin n) ℝ)).mulVec z))
            (dotProductEquiv ℝ (Fin n) xdesc) =
          conjugate_function f
            (dotProductEquiv ℝ (Fin n)
              (((A : Matrix (Fin n) (Fin n) ℝ)).mulVec xdesc)) := by
      -- The orthogonal conjugate transport law matches the explicit `mulVec` presentation.
      change conjugate_function (fun z : Fin n → ℝ ↦ f (A • z))
          (dotProductEquiv ℝ (Fin n) xdesc) =
        conjugate_function f
          (dotProductEquiv ℝ (Fin n) (A • xdesc))
      exact conjugate_function.precompose_orthogonal_eq A f xdesc
    -- The conjugate at `x` is the conjugate at `|x|↓` after the corresponding signed permutation.
    calc
      conjugate_function f (dotProductEquiv ℝ (Fin n) x) =
          conjugate_function f
            (dotProductEquiv ℝ (Fin n)
              (((A : Matrix (Fin n) (Fin n) ℝ)).mulVec xdesc)) := by
                rw [hA_to_x]
      _ = conjugate_function
            (fun z : Fin n → ℝ ↦
              f (((A : Matrix (Fin n) (Fin n) ℝ)).mulVec z))
            (dotProductEquiv ℝ (Fin n) xdesc) := by
              symm
              exact hconj_transport
      _ = conjugate_function f (dotProductEquiv ℝ (Fin n) xdesc) := by
            rw [hpre]
