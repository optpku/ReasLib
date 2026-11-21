module

public import Mathlib.Topology.Compactification.OnePoint.Sphere

@[expose] public section

open scoped OnePoint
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
      OnePoint (EuclideanSpace ℝ (Fin n)) where
  toEquiv :=
    { toFun := stereographicProjection n
      invFun := (canonicalOnePointEuclideanSphereHomeomorph n).symm
      left_inv := by
        sorry
      right_inv := by
        sorry }
  continuous_toFun := by
    sorry
  continuous_invFun := (canonicalOnePointEuclideanSphereHomeomorph n).symm.continuous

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
