/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.OrthantImage
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.Analysis.Convex.Cone.Dual
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Farkas's lemma for homogeneous inequalities

For a real matrix `A`, the inequality `c · x ≤ 0` holds for every `x` satisfying
`A x ≤ 0` exactly when `Aᵀ y = c` has a nonnegative solution `y`. Equivalently,
`c` lies in the image of the nonnegative orthant under `Aᵀ`. The module also
identifies the dual of the negative transpose image with the cone of solutions
to `A x ≤ 0`.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 2.
-/

open Matrix

@[expose] public section

variable {m n : ℕ}

/-- The image of the nonnegative orthant under the transpose matrix linear map. -/
noncomputable abbrev transpose_nonnegative_cone (A : Matrix (Fin m) (Fin n) ℝ) :
    PointedCone ℝ (Fin n → ℝ) :=
  (PointedCone.positive ℝ (Fin m → ℝ)).map Aᵀ.mulVecLin

/-- Membership in the transpose image cone is equivalent to a nonnegative multiplier
solving the transpose matrix equation. -/
@[simp] theorem mem_transpose_nonnegative_cone
    (A : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → ℝ) :
    c ∈ transpose_nonnegative_cone A ↔
      ∃ y ∈ Set.Ici (0 : Fin m → ℝ), Aᵀ *ᵥ y = c := by
  constructor
  · intro hc
    change c ∈ ((PointedCone.positive ℝ (Fin m → ℝ)).map Aᵀ.mulVecLin :
        PointedCone ℝ (Fin n → ℝ)) at hc
    rcases (PointedCone.mem_map).mp hc with ⟨y, hy, hyc⟩
    refine ⟨y, ?_, ?_⟩
    · simpa [PointedCone.mem_positive] using hy
    have hyc' : y ᵥ* A = c := by
      simpa [Matrix.mulVecLin_apply] using hyc
    exact (Matrix.mulVec_transpose A y).trans hyc'
  · rintro ⟨y, hy, hyc⟩
    change c ∈ ((PointedCone.positive ℝ (Fin m → ℝ)).map Aᵀ.mulVecLin :
        PointedCone ℝ (Fin n → ℝ))
    refine (PointedCone.mem_map).2 ⟨y, ?_, ?_⟩
    · simpa [PointedCone.mem_positive] using hy
    have hyc' : y ᵥ* A = c := (Matrix.mulVec_transpose A y).symm.trans hyc
    simpa [Matrix.mulVecLin_apply] using hyc'

namespace Matrix

/-- The dual of the negative transpose image of the nonnegative orthant consists
exactly of vectors satisfying the nonpositive matrix inequalities. -/
theorem mem_dual_negativeTransposeImage_iff
    (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    x ∈ PointedCone.dual (dotProductBilin ℝ ℝ)
        ((((PointedCone.positive ℝ (Fin m → ℝ)).map (-Aᵀ).mulVecLin :
            PointedCone ℝ (Fin n → ℝ)) : Set (Fin n → ℝ))) ↔
      A *ᵥ x ≤ (0 : Fin m → ℝ) := by
  constructor
  · intro hx i
    -- Test the dual inequality on the image of the `i`th coordinate basis vector.
    have hmem :
        (-A).row i ∈
          (PointedCone.positive ℝ (Fin m → ℝ)).map (-Aᵀ).mulVecLin := by
      rw [PointedCone.mem_map]
      refine ⟨Pi.single i 1, ?_, ?_⟩
      · simp [PointedCone.mem_positive]
      · ext j
        simp
    have h := hx hmem
    -- Rewrite the tested generator into the corresponding coordinate of `A *ᵥ x`.
    simpa [dotProductBilin, Matrix.mulVec, dotProduct, neg_dotProduct] using h
  · intro hx z hz
    -- Pull a point of the image cone back to a nonnegative multiplier `y`.
    rcases (PointedCone.mem_map).mp hz with ⟨y, hy, rfl⟩
    have hy' : (0 : Fin m → ℝ) ≤ y := by
      simpa [PointedCone.mem_positive] using hy
    have hAy : 0 ≤ dotProduct y (-(A *ᵥ x)) := by
      refine dotProduct_nonneg_of_nonneg hy' ?_
      simpa using! fun i ↦ neg_nonneg.mpr (hx i)
    -- Rewrite the dual pairing through the transpose matrix identity.
    simpa [dotProductBilin, Matrix.mulVecLin_apply, Matrix.dotProduct_mulVec,
      Matrix.mulVec_transpose, dotProduct_neg] using! hAy

/-- The negative of a vector belongs to the negative transpose image cone exactly
when the vector has a nonnegative transpose preimage. -/
theorem neg_mem_negativeTransposeImage_iff
    (c : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    -c ∈ (PointedCone.positive ℝ (Fin m → ℝ)).map (-Aᵀ).mulVecLin ↔
      ∃ y ∈ Set.Ici (0 : Fin m → ℝ), Aᵀ *ᵥ y = c := by
  constructor
  · intro hc
    rcases (PointedCone.mem_map).mp hc with ⟨y, hy, hAy⟩
    refine ⟨y, ?_, ?_⟩
    · simpa [PointedCone.mem_positive] using hy
    -- Cancel the global minus sign to recover the certificate equation.
    have hneg : -(Aᵀ *ᵥ y) = -c := by
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec_transpose] using hAy
    exact neg_injective hneg
  · rintro ⟨y, hy, hAy⟩
    rw [PointedCone.mem_map]
    refine ⟨y, ?_, ?_⟩
    · simpa [PointedCone.mem_positive] using hy
    -- Reinsert the global minus sign so the witness lands in the negative image cone.
    have hneg : -(Aᵀ *ᵥ y) = -c := congrArg Neg.neg hAy
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_transpose] using hneg

/-- The negative transpose image of the nonnegative orthant is closed. -/
private theorem negativeTransposeImage_isClosed
    (A : Matrix (Fin m) (Fin n) ℝ) :
    IsClosed ((((PointedCone.positive ℝ (Fin m → ℝ)).map (-Aᵀ).mulVecLin :
      PointedCone ℝ (Fin n → ℝ)) : Set (Fin n → ℝ))) := by
  simpa only [PointedCone.coe_map, PointedCone.positive] using!
    NonnegativeOrthant.isClosed_image (-Aᵀ).mulVecLin

end Matrix

/-- For a real matrix and a vector, universal nonpositivity of the vector pairing
on the nonpositive matrix constraints is equivalent to a nonnegative transpose certificate. -/
theorem farkas_lemma_second_formulation
    (c : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    (∀ x : Fin n → ℝ, A *ᵥ x ≤ (0 : Fin m → ℝ) → dotProduct c x ≤ 0) ↔
      ∃ y ∈ Set.Ici (0 : Fin m → ℝ), Aᵀ *ᵥ y = c := by
  constructor
  · intro hA
    by_contra hno
    let imageCone : ProperCone ℝ (Fin n → ℝ) :=
      ⟨(PointedCone.positive ℝ (Fin m → ℝ)).map (-Aᵀ).mulVecLin, Matrix.negativeTransposeImage_isClosed A⟩
    have hnegc_notmem' :
        -c ∉ (imageCone : Set (Fin n → ℝ)) := by
      intro hc
      exact hno <| (Matrix.neg_mem_negativeTransposeImage_iff c A).mp (by simpa [imageCone] using hc)
    obtain ⟨f, hf_nonneg, hfc_neg⟩ :=
      ProperCone.hyperplane_separation_point imageCone hnegc_notmem'
    let x : Fin n → ℝ := (dotProductEquiv ℝ (Fin n)).symm f.toLinearMap
    have hf_apply_dotProduct : ∀ v : Fin n → ℝ, f v = dotProduct x v := by
      intro v
      have hxeq : dotProductEquiv ℝ (Fin n) x = f.toLinearMap := by
        simp [x]
      have hxev := congrArg (fun g : Module.Dual ℝ (Fin n → ℝ) ↦ g v) hxeq
      simpa [dotProductEquiv] using hxev.symm
    have hx_dual :
        x ∈ PointedCone.dual (dotProductBilin ℝ ℝ)
          ((((PointedCone.positive ℝ (Fin m → ℝ)).map (-Aᵀ).mulVecLin :
              PointedCone ℝ (Fin n → ℝ)) : Set (Fin n → ℝ))) := by
      intro z hz
      change 0 ≤ dotProduct z x
      rw [dotProduct_comm, ← hf_apply_dotProduct z]
      exact hf_nonneg z hz
    have hx_nonpos : A *ᵥ x ≤ (0 : Fin m → ℝ) :=
      (Matrix.mem_dual_negativeTransposeImage_iff A x).mp hx_dual
    have hx_pos : 0 < dotProduct c x := by
      have hneg : dotProduct (-c) x < 0 := by
        rw [← dotProduct_comm x (-c), ← hf_apply_dotProduct (-c)]
        exact hfc_neg
      have hneg' : -(dotProduct c x) < 0 := by
        simpa [dotProduct_neg, dotProduct_comm] using hneg
      linarith
    exact (not_lt_of_ge (hA x hx_nonpos) hx_pos).elim
  · rintro ⟨y, hy_nonneg, hy_eq⟩ x hx
    have hy_nonneg' : (0 : Fin m → ℝ) ≤ y := hy_nonneg
    have hneg_mulVec_nonneg : (0 : Fin m → ℝ) ≤ -(A *ᵥ x) := by
      simpa using! fun i ↦ neg_nonneg.mpr (hx i)
    have hpair_nonneg : 0 ≤ dotProduct y (-(A *ᵥ x)) := by
      exact dotProduct_nonneg_of_nonneg hy_nonneg' hneg_mulVec_nonneg
    have hpair_nonpos : dotProduct y (A *ᵥ x) ≤ 0 := by
      simpa [dotProduct_neg] using! hpair_nonneg
    -- Rewrite the objective through the transpose certificate and close by coordinatewise
    -- nonnegativity.
    calc
      dotProduct c x = dotProduct (Aᵀ *ᵥ y) x := by rw [hy_eq]
      _ = dotProduct y (A *ᵥ x) := by rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      _ ≤ 0 := hpair_nonpos

/-- Universal nonpositivity on the nonpositive matrix constraints is equivalent
to membership in the transpose image of the nonnegative orthant. -/
theorem farkas_lemma_second_formulation_iff_mem_transpose_nonnegative_cone
    (c : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    (∀ x : Fin n → ℝ, A *ᵥ x ≤ (0 : Fin m → ℝ) → dotProduct c x ≤ 0) ↔
      c ∈ transpose_nonnegative_cone A := by
  rw [farkas_lemma_second_formulation, mem_transpose_nonnegative_cone]
