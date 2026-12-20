/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Zhiyan Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Rotational symmetry and the Euclidean norm

A function on real Euclidean coordinates is invariant under all linear
isometries exactly when it factors through the Euclidean norm. The norm
is encoded as a one-coordinate vector, and the module proves convexity of
the nonnegative ray in that coordinate space. The factorization includes
the zero-dimensional case.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 12.
-/

@[expose] public section

open scoped InnerProductSpace Pointwise

/-- A coordinate function is rotationally symmetric if transporting any Euclidean
linear isometry to its coordinate domain leaves the function invariant. -/
def IsRotationallySymmetric {α : Type*} (n : Nat) (f : (Fin n → Real) → α) : Prop :=
  let eL : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → Real) := EuclideanSpace.equiv (Fin n) ℝ
  ∀ O : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), ∀ x : Fin n → Real,
    f (eL (O (eL.symm x))) = f x

/-- The Euclidean norm on `Fin n → ℝ`, defined via the equivalence with `EuclideanSpace`. -/
noncomputable def euclidNorm (n : Nat) (x : Fin n → Real) : Real :=
  ‖(EuclideanSpace.equiv (Fin n) ℝ).symm x‖

/-- The nonnegative ray in `Fin 1 → ℝ` used to model `[0, +∞)`. -/
def nonnegRay : Set (Fin 1 → Real) := {r : Fin 1 → Real | 0 ≤ r 0}

/-- The nonnegative ray `nonnegRay` is convex. -/
lemma convex_nonnegRay : Convex ℝ (nonnegRay) := by
  let evalZero : (Fin 1 → Real) →ₗ[ℝ] Real := LinearMap.proj 0
  exact (convex_Ici (0 : Real)).linear_preimage evalZero

/-- A function invariant under every Euclidean linear isometry is precisely one that
factors through the Euclidean norm, encoded as a one-coordinate vector. -/
theorem isRotationallySymmetric_iff_exists_norm_comp {α : Type*} (n : Nat)
    (f : (Fin n → Real) → α) :
    IsRotationallySymmetric n f ↔
      ∃ g : (Fin 1 → Real) → α, ∀ x : Fin n → Real, f x = g (fun _ : Fin 1 => euclidNorm n x) := by
  classical
  constructor
  · intro hrot
    by_cases hn : n = 0
    · subst hn
      refine ⟨fun _ => f 0, ?_⟩
      intro x
      have hx : x = (0 : Fin 0 → Real) := Subsingleton.elim x 0
      subst hx
      simp
    ·
      have hn' : 0 < n := Nat.pos_of_ne_zero hn
      let eL : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → Real) := EuclideanSpace.equiv (Fin n) ℝ
      have hrot' :
          ∀ O : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), ∀ x : Fin n → Real,
            f (eL (O (eL.symm x))) = f x := by
        simpa [IsRotationallySymmetric, eL] using hrot
      let i0 : Fin n := ⟨0, hn'⟩
      let u0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i0 1
      have hu0 : ‖u0‖ = 1 := by simp [u0]
      refine ⟨fun r => f (eL ((r 0) • u0)), ?_⟩
      intro x
      let ux : EuclideanSpace ℝ (Fin n) := eL.symm x
      let y : Fin n → Real := eL ((‖ux‖ : Real) • u0)
      have hxy : ‖ux‖ = ‖(‖ux‖ : Real) • u0‖ := by
        simp [hu0, norm_smul]
      let O := Submodule.reflection (ℝ ∙ (ux - (‖ux‖ : Real) • u0))ᗮ
      have hO : O ux = (‖ux‖ : Real) • u0 := Submodule.reflection_sub hxy
      calc
        f x = f (eL (O ux)) := by simpa [ux] using (hrot' O x).symm
        _ = f y := by simp [y, hO]
        _ = (fun r => f (eL ((r 0) • u0))) (fun _ : Fin 1 => euclidNorm n x) := by
              simp [y, euclidNorm, ux, eL]
  · rintro ⟨g, hg⟩
    intro O x
    -- Unfold the definition and use invariance of `euclidNorm` under Euclidean isometries.
    classical
    let eL : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → Real) := EuclideanSpace.equiv (Fin n) ℝ
    have hnorm :
        euclidNorm n (eL (O (eL.symm x))) = euclidNorm n x := by
      simp [euclidNorm, eL]
    rw [hg (eL (O (eL.symm x))), hg x]
    simp [hnorm]
