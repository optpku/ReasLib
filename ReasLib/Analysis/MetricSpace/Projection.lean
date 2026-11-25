module

public import Mathlib.Topology.MetricSpace.HausdorffDistance

open Metric

universe u

variable {E : Type u} [PseudoMetricSpace E]

/-- In a pseudometric space, a point `p ∈ Q` is a projection of `x` onto `Q` when its distance to `x`
realizes the distance `Metric.infDist x Q` from `x` to the set `Q`. -/
@[expose] public def IsProjectionPointOn (Q : Set E) (x p : E) : Prop :=
  p ∈ Q ∧ dist x p = infDist x Q

/-- A point is a projection of `x` onto `Q` exactly when it lies in `Q` and its distance to `x`
equals the infimum of the distance function on `Q`. -/
-- Proof sketch: if `p` is a projection point, then `p ∈ Q`, so `Q` is nonempty and
-- `Metric.isGLB_infDist` identifies `infDist x Q` with the infimum of `((dist x ·) '' Q)`;
-- conversely, the displayed equality is exactly the defining equality after rewriting that
-- infimum as `infDist x Q`.
public theorem isProjectionPointOn_iff_eq_sInf {Q : Set E} {x p : E} :
    IsProjectionPointOn Q x p ↔
      p ∈ Q ∧ dist x p = sInf ((dist x ·) '' Q) := by
  constructor <;> rintro ⟨hpQ, hp⟩
  · have hinf : IsGLB ((dist x ·) '' Q) (infDist x Q) :=
      Metric.isGLB_infDist ⟨p, hpQ⟩
    exact ⟨hpQ, hp.trans (hinf.csInf_eq ⟨_, ⟨p, hpQ, rfl⟩⟩).symm⟩
  · have hinf : IsGLB ((dist x ·) '' Q) (infDist x Q) :=
      Metric.isGLB_infDist ⟨p, hpQ⟩
    exact ⟨hpQ, hp.trans (hinf.csInf_eq ⟨_, ⟨p, hpQ, rfl⟩⟩)⟩
