/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Zhiyan Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Symmetrization and diagonalization of real quadratic forms

Taking the symmetric part of a real linear operator preserves its
dot-product quadratic form. For a symmetric positive semidefinite operator,
the spectral theorem gives an invertible linear change of coordinates
expressing the quadratic form as a weighted sum of coordinate squares
with nonnegative weights.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 12.
-/

public section

open scoped BigOperators Matrix RealInnerProductSpace

/-- Replace a linear map by its dot-product symmetric part without changing the associated
quadratic form `x ↦ x ⬝ᵥ Q x`. This is implemented by transporting to `EuclideanSpace` and
symmetrizing using the adjoint. -/
lemma linearMap_symmPart_dotProduct_preserves_quadratic {n : Nat}
    (Q : (Fin n → Real) →ₗ[ℝ] (Fin n → Real)) :
    ∃ Qs : (Fin n → Real) →ₗ[ℝ] (Fin n → Real),
      (∀ x y : Fin n → Real, (Qs x) ⬝ᵥ y = x ⬝ᵥ Qs y) ∧
        ∀ x : Fin n → Real, (x ⬝ᵥ Qs x : Real) = (x ⬝ᵥ Q x : Real) := by
  classical
  let eL : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → Real) := EuclideanSpace.equiv (Fin n) ℝ
  let Qe : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    eL.symm.toLinearMap ∘ₗ Q ∘ₗ eL.toLinearMap
  let Qse : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((1 / 2 : Real) • (Qe + LinearMap.adjoint Qe))
  let Qs : (Fin n → Real) →ₗ[ℝ] (Fin n → Real) :=
    eL.toLinearMap ∘ₗ Qse ∘ₗ eL.symm.toLinearMap
  refine ⟨Qs, ?_, ?_⟩
  · intro x y
    have hQse_symm :
        ∀ u v : EuclideanSpace ℝ (Fin n),
          inner ℝ (Qse u) v = inner ℝ u (Qse v) := by
      intro u v
      have hleft : inner ℝ ((LinearMap.adjoint Qe) u) v = inner ℝ u (Qe v) := by
        simpa using (LinearMap.adjoint_inner_left (A := Qe) (x := v) (y := u))
      have hright : inner ℝ u ((LinearMap.adjoint Qe) v) = inner ℝ (Qe u) v := by
        simpa using (LinearMap.adjoint_inner_right (A := Qe) (x := u) (y := v))
      -- Expand both sides, then use the defining properties of the adjoint.
      simp [Qse, inner_add_left, inner_smul_left, inner_add_right, inner_smul_right, hleft, hright,
        add_comm]
    -- Translate dot products into `EuclideanSpace` inner products and use symmetry of `Qse`.
    -- Start by rewriting dot products via `EuclideanSpace.inner_toEuclidean_eq_dotProduct`.
    rw [(EuclideanSpace.inner_toEuclidean_eq_dotProduct (Qs x) y).symm]
    rw [(EuclideanSpace.inner_toEuclidean_eq_dotProduct x (Qs y)).symm]
    -- Normalize the bridge maps back to `eL.symm` (Lean may display these as `WithLp.toLp`).
    change inner ℝ (eL.symm (Qs x)) (eL.symm y) = inner ℝ (eL.symm x) (eL.symm (Qs y))
    -- Cancel the `EuclideanSpace.equiv`/`symm` bridges.
    have hcancel1 : eL.symm (Qs x) = Qse (eL.symm x) := by
      simp [Qs, LinearMap.comp_apply]
    have hcancel2 : eL.symm (Qs y) = Qse (eL.symm y) := by
      simp [Qs, LinearMap.comp_apply]
    simpa [hcancel1, hcancel2] using hQse_symm (eL.symm x) (eL.symm y)
  · intro x
    -- Reduce to the corresponding statement on `EuclideanSpace`.
    have hx :
        (x ⬝ᵥ Qs x : Real) =
          inner ℝ (eL.symm x) (eL.symm (Qs x)) := by
      simpa using! (EuclideanSpace.inner_toEuclidean_eq_dotProduct x (Qs x)).symm
    have hxQ :
        (x ⬝ᵥ Q x : Real) =
          inner ℝ (eL.symm x) (eL.symm (Q x)) := by
      simpa using! (EuclideanSpace.inner_toEuclidean_eq_dotProduct x (Q x)).symm
    have hcancel : eL.symm (Qs x) = Qse (eL.symm x) := by
      simp [Qs, LinearMap.comp_apply]
    have hQcancel : eL.symm (Q x) = Qe (eL.symm x) := by
      simp [Qe, LinearMap.comp_apply]
    -- Show `inner u (Qse u) = inner u (Qe u)` for `u = eL.symm x`.
    have hquad :
        inner ℝ (eL.symm x) (Qse (eL.symm x)) = inner ℝ (eL.symm x) (Qe (eL.symm x)) := by
      have hadj :
          inner ℝ (eL.symm x) ((LinearMap.adjoint Qe) (eL.symm x)) =
            inner ℝ (Qe (eL.symm x)) (eL.symm x) := by
        simpa using
          (LinearMap.adjoint_inner_right (A := Qe) (x := eL.symm x) (y := eL.symm x))
      calc
        inner ℝ (eL.symm x) (Qse (eL.symm x)) =
            inner ℝ (eL.symm x)
              (((1 / 2 : Real) • (Qe + LinearMap.adjoint Qe)) (eL.symm x)) := by
                simp [Qse]
        _ = (1 / 2 : Real) *
              (inner ℝ (eL.symm x) (Qe (eL.symm x)) +
                inner ℝ (eL.symm x) ((LinearMap.adjoint Qe) (eL.symm x))) := by
              simp [LinearMap.add_apply, inner_add_right, inner_smul_right, mul_add]
        _ = (1 / 2 : Real) *
              (inner ℝ (eL.symm x) (Qe (eL.symm x)) +
                inner ℝ (Qe (eL.symm x)) (eL.symm x)) := by
              simp [hadj]
        _ = (1 / 2 : Real) *
              (inner ℝ (eL.symm x) (Qe (eL.symm x)) +
                inner ℝ (eL.symm x) (Qe (eL.symm x))) := by
              simp [real_inner_comm]
        _ = inner ℝ (eL.symm x) (Qe (eL.symm x)) := by ring
    -- Translate back to dot products.
    simpa [hx, hxQ, hcancel, hQcancel] using hquad

/-- Diagonalize a dot-product symmetric positive semidefinite linear operator on `ℝ^n` by
transporting to `EuclideanSpace` and applying the spectral theorem. -/
lemma exists_linearEquiv_diagonalize_psd_dotProduct {n : Nat}
    (Q : (Fin n → Real) →ₗ[ℝ] (Fin n → Real))
    (hQsymm : ∀ x y : Fin n → Real, (Q x) ⬝ᵥ y = x ⬝ᵥ Q y)
    (hpsd : ∀ x : Fin n → Real, 0 ≤ x ⬝ᵥ Q x) :
    ∃ (A : (Fin n → Real) ≃ₗ[ℝ] (Fin n → Real)) (d : Fin n → Real),
      (∀ i : Fin n, 0 ≤ d i) ∧ ∀ x : Fin n → Real, (x ⬝ᵥ Q x : Real) = ∑ i, d i * (A x i) ^ 2 := by
  classical
  let eL : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → Real) := EuclideanSpace.equiv (Fin n) ℝ
  let e : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] (Fin n → Real) := eL.toLinearEquiv
  let Qe : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    e.symm.toLinearMap ∘ₗ Q ∘ₗ e.toLinearMap
  have hQe_symm : LinearMap.IsSymmetric Qe := by
    -- Convert to dot products via `EuclideanSpace.inner_toEuclidean_eq_dotProduct` and apply `hQsymm`.
    intro u v
    have hu :
        inner ℝ (Qe u) v =
          (Q (e u) ⬝ᵥ e v : Real) := by
      -- `inner (Qe u) v = ⬝ᵥ` of the corresponding vectors in `Fin n → ℝ`.
      have :=
        EuclideanSpace.inner_toEuclidean_eq_dotProduct (Q (e u)) (e v)
      simpa [Qe, eL, e, LinearMap.comp_apply] using this
    have hv :
        inner ℝ u (Qe v) =
          (e u ⬝ᵥ Q (e v) : Real) := by
      have :=
        EuclideanSpace.inner_toEuclidean_eq_dotProduct (e u) (Q (e v))
      simpa [Qe, eL, e, LinearMap.comp_apply] using this
    -- Now use dot-product symmetry of `Q`.
    simpa [hu, hv] using congrArg (fun r : Real => r) (hQsymm (e u) (e v))
  have hpsdE : ∀ u : EuclideanSpace ℝ (Fin n), 0 ≤ inner ℝ u (Qe u) := by
    intro u
    have hu :
        inner ℝ u (Qe u) = (e u ⬝ᵥ Q (e u) : Real) := by
      have :=
        EuclideanSpace.inner_toEuclidean_eq_dotProduct (e u) (Q (e u))
      simpa [Qe, eL, e, LinearMap.comp_apply] using this
    simpa [hu, dotProduct_comm] using hpsd (e u)
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by
    simp
  let b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    hQe_symm.eigenvectorBasis (n := n) hn
  let d : Fin n → Real := fun i => hQe_symm.eigenvalues hn i
  have hd_nonneg : ∀ i : Fin n, 0 ≤ d i := by
    intro i
    have hpos := hpsdE (b i)
    have hb :
        inner ℝ (b i) (Qe (b i)) = d i := by
      have hTb :
          Qe (b i) = (d i) • b i := by
        dsimp [b, d]
        exact hQe_symm.apply_eigenvectorBasis (hn := hn) (i := i)
      -- `⟪b i, d i • b i⟫ = d i`.
      simp [hTb, d, b, inner_smul_right]
    simpa [hb] using hpos
  -- Define the linear equivalence giving eigen-coordinates on `Fin n → ℝ`.
  let A : (Fin n → Real) ≃ₗ[ℝ] (Fin n → Real) :=
    (eL.symm.toLinearEquiv.trans (b.repr.toLinearEquiv)).trans e
  refine ⟨A, d, hd_nonneg, ?_⟩
  intro x
  -- Convert the dot product into an inner product on `EuclideanSpace`.
  have hxInner :
      (x ⬝ᵥ Q x : Real) = inner ℝ (eL.symm x) (Qe (eL.symm x)) := by
    have := (EuclideanSpace.inner_toEuclidean_eq_dotProduct x (Q x)).symm
    -- `eL.symm (Q x) = Qe (eL.symm x)`.
    simpa [Qe, eL, e, LinearMap.comp_apply] using! this
  -- Expand the quadratic form in the eigenbasis coordinates.
  have hdiag :
      inner ℝ (eL.symm x) (Qe (eL.symm x)) =
        ∑ i : Fin n, d i * (A x i) ^ 2 := by
    -- Express `⟪u, Qe u⟫` in the orthonormal eigenbasis coordinates.
    set u : EuclideanSpace ℝ (Fin n) := eL.symm x
    have hsum :
        inner ℝ u (Qe u) = ∑ i : Fin n, (b.repr u i) * (b.repr (Qe u) i) := by
      -- Parseval in an orthonormal basis, rewritten using `repr`.
      simpa [OrthonormalBasis.repr_apply_apply, real_inner_comm, u] using
        (OrthonormalBasis.sum_inner_mul_inner (b := b) (x := u) (y := Qe u)).symm
    have hscale :
        ∀ i : Fin n, b.repr (Qe u) i = d i * b.repr u i := by
      intro i
      have := hQe_symm.eigenvectorBasis_apply_self_apply (hn := hn) (v := u) (i := i)
      -- This lemma is stated for `hQe_symm.eigenvectorBasis hn`, which is `b`.
      simpa [b, d, u, mul_assoc, mul_left_comm, mul_comm] using this
    have hAcoord : ∀ i : Fin n, b.repr u i = A x i := by
      intro i
      simp [A, u, eL, e]
    calc
      inner ℝ (eL.symm x) (Qe (eL.symm x)) =
          ∑ i : Fin n, (b.repr u i) * (b.repr (Qe u) i) := by
            simpa [u] using hsum
      _ = ∑ i : Fin n, d i * (b.repr u i) ^ 2 := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            simp [hscale i, pow_two, mul_assoc, mul_comm]
      _ = ∑ i : Fin n, d i * (A x i) ^ 2 := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            simp [hAcoord i]
  -- Finish.
  simpa [hxInner] using hdiag
