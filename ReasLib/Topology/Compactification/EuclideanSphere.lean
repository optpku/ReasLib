/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# Stereographic projection and one-point compactification

The one-point compactification of real Euclidean `n`-space is compact and
Hausdorff. Stereographic projection gives a homeomorphism from the unit
`n`-sphere to this compactification. It sends the north pole to infinity and
sends a point with coordinates `(y, t)` away from the pole to `y / (1 - t)`.

## References

* Otto Forster, *Lectures on Riemann Surfaces*, Chapter 1.
-/

@[expose] public section

open scoped InnerProductSpace OnePoint
open Metric

noncomputable section

/-- Compactness of the canonical one-point compactification of a finite-dimensional Euclidean space. -/
theorem onePointEuclidean_compact (n : ℕ) :
    CompactSpace (OnePoint (EuclideanSpace ℝ (Fin n))) :=
  inferInstance

/-- Hausdorffness of the canonical one-point compactification of a finite-dimensional Euclidean space. -/
theorem onePointEuclidean_hausdorff (n : ℕ) :
    T2Space (OnePoint (EuclideanSpace ℝ (Fin n))) :=
  inferInstance

/-- The coordinate stereographic projection from the unit sphere to the one-point compactification. -/
def stereographicProjection (n : ℕ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      OnePoint (EuclideanSpace ℝ (Fin n)) :=
  fun x ↦
    let e : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ]
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) :=
      EuclideanSpace.finAddEquivProd
    let y : EuclideanSpace ℝ (Fin n) :=
      (e x.1).1
    let t : ℝ :=
      ((e x.1).2 : EuclideanSpace ℝ (Fin 1)) 0
    if t = 1 then
      (∞ : OnePoint (EuclideanSpace ℝ (Fin n)))
    else
      (((1 : ℝ) / (1 - t)) • y : EuclideanSpace ℝ (Fin n))

/-- The definitional coordinate formula for `stereographicProjection`. -/
theorem stereographicProjection_def (n : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    stereographicProjection n x =
      let e : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ]
          EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) :=
        EuclideanSpace.finAddEquivProd
      let y : EuclideanSpace ℝ (Fin n) :=
        (e x.1).1
      let t : ℝ :=
        ((e x.1).2 : EuclideanSpace ℝ (Fin 1)) 0
      if t = 1 then
        (∞ : OnePoint (EuclideanSpace ℝ (Fin n)))
      else
        (((1 : ℝ) / (1 - t)) • y : EuclideanSpace ℝ (Fin n)) := rfl

/-- The finite-dimensional rank identity used by the sphere/compactification equivalence. -/
theorem finrank_euclideanSpace_add_one_eq_card_fin_succ (n : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) + 1 = Fintype.card (Fin (n + 1)) := by
  simp

/-- The canonical homeomorphism between the unit sphere and the one-point compactification. -/
def canonicalOnePointEuclideanSphereHomeomorph (n : ℕ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ
      OnePoint (EuclideanSpace ℝ (Fin n)) :=
  (onePointEquivSphereOfFinrankEq (finrank_euclideanSpace_add_one_eq_card_fin_succ n)).symm

/-- A bundled homeomorphism whose forward map is the coordinate stereographic projection. -/
def stereographicProjectionHomeomorph (n : ℕ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ
      OnePoint (EuclideanSpace ℝ (Fin n)) := by
  let v : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single (Fin.last n) 1
  let split : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) :=
    EuclideanSpace.finAddEquivProd
  have inner_v (x : EuclideanSpace ℝ (Fin (n + 1))) : inner ℝ v x = (split x).2 0 := by
    dsimp only [v]
    rw [EuclideanSpace.inner_single_left]
    simp only [map_one, one_mul]
    rfl
  have first_v : (split v).1 = 0 := by
    ext i
    change EuclideanSpace.single (Fin.last n) (1 : ℝ) (Fin.castAdd 1 i) = 0
    have hi : Fin.castAdd 1 i ≠ Fin.last n := fun h =>
      Nat.ne_of_lt i.isLt (congrArg Fin.val h)
    simp [hi]
  let coordinates : (ℝ ∙ v)ᗮ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun x => (split x.1).1
      invFun := fun y => ⟨split.symm (y, 0), by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_v]
        simp⟩
      left_inv := fun x => by
        apply Subtype.ext
        apply split.injective
        have hx : (split x.1).2 = 0 := by
          ext i
          rw [Subsingleton.elim i (0 : Fin 1)]
          change (split x.1).2 0 = (0 : ℝ)
          rw [← inner_v]
          exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp x.property
        change split (split.symm ((split x.1).1, 0)) = split x.1
        rw [ContinuousLinearEquiv.apply_symm_apply]
        exact Prod.ext rfl hx.symm
      right_inv := fun y => by simp
      map_add' := fun x y => by
        change (split (x.1 + y.1)).1 = _
        simp
      map_smul' := fun c x => by
        change (split (c • x.1)).1 = _
        simp }
  have hv : ‖v‖ = 1 := by simp [v]
  have coordinates_projection (x : EuclideanSpace ℝ (Fin (n + 1))) :
      coordinates ((ℝ ∙ v)ᗮ.orthogonalProjectionOnto x) = (split x).1 := by
    have h := (ℝ ∙ v).starProjection_add_starProjection_orthogonal x
    rw [Submodule.starProjection_unit_singleton ℝ hv] at h
    let first : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      (ContinuousLinearMap.fst ℝ _ _).comp split.toContinuousLinearMap
    have hfst := congrArg first h
    rw [map_add, map_smul] at hfst
    change inner ℝ v x • (split v).1 +
      coordinates ((ℝ ∙ v)ᗮ.orthogonalProjectionOnto x) = (split x).1 at hfst
    rwa [first_v, smul_zero, zero_add] at hfst
  let pole : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    ⟨v, by simp [hv]⟩
  let sphere := onePointHyperplaneHomeoUnitSphere hv
  -- Mathlib's stereographic chart has an extra factor of two.
  let half := LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin n)) (1 / 2 : ℝ) (by norm_num)
  let chart := (coordinates.trans half).toContinuousLinearEquiv.toHomeomorph.onePointCongr
  let e := sphere.symm.trans chart
  have he (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
      e x = stereographicProjection n x := by
    have hpole : (split x.1).2 0 = 1 ↔ x = pole := by
      rw [← inner_v, inner_eq_one_iff_of_norm_eq_one hv (norm_eq_of_mem_sphere x)]
      exact ⟨fun h => Subtype.ext h.symm, fun h => (congrArg Subtype.val h).symm⟩
    change chart (sphere.symm x) = stereographicProjection n x
    rw [stereographicProjection_def]
    by_cases hx : x = pole
    · have hInfinity : sphere.symm x = ∞ := by
        apply sphere.injective
        rw [sphere.apply_symm_apply, hx]
        rfl
      rw [hInfinity, ite_eq_left (hpole.mpr hx)]
      rfl
    · have hpre : sphere.symm x = ↑(stereographic hv x) := by
        apply sphere.injective
        rw [sphere.apply_symm_apply]
        change x = (stereographic hv).symm (stereographic hv x)
        exact ((stereographic hv).left_inv (by simpa [pole] using hx)).symm
      rw [hpre, ite_eq_right (fun h => hx (hpole.mp h))]
      apply congrArg ((↑) : EuclideanSpace ℝ (Fin n) → OnePoint (EuclideanSpace ℝ (Fin n)))
      change (1 / 2 : ℝ) • coordinates (stereographic hv x) = _
      rw [stereographic_apply, map_smul, coordinates_projection, smul_smul, inner_v]
      congr 1
      ring
  exact
    { toEquiv :=
        { toFun := stereographicProjection n
          invFun := e.symm
          left_inv := fun x => by
            rw [← he x]
            exact e.symm_apply_apply x
          right_inv := fun x => by
            rw [← he (e.symm x)]
            exact e.apply_symm_apply x }
      continuous_toFun := (funext he) ▸ e.continuous
      continuous_invFun := e.symm.continuous }

@[simp] theorem stereographicProjectionHomeomorph_apply (n : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    stereographicProjectionHomeomorph n x = stereographicProjection n x :=
  rfl

/-- The explicit stereographic projection is a homeomorphism. -/
theorem stereographicProjection_homeomorphism (n : ℕ) :
    IsHomeomorph (stereographicProjection n) := by
  have hfun : (fun x => stereographicProjectionHomeomorph n x) = stereographicProjection n := by
    funext x
    exact stereographicProjectionHomeomorph_apply n x
  rw [← hfun]
  exact (stereographicProjectionHomeomorph n).isHomeomorph
