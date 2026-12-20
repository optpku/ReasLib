/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Group.Basic
public import ReasLib.Topology.Semicontinuity.Envelope

/-!
# Ball envelopes of extended-real functions

For an extended-real-valued function on a normed additive commutative group, the lower
ball envelope takes the supremum over positive radii of the infima on open balls centered
at the point. The upper ball envelope takes the infimum of the corresponding suprema.
The lower and upper envelopes bound the original function from below and above,
respectively. A lower semicontinuous function equals its lower ball envelope.
-/

@[expose] public section

namespace ERealFunction

variable {X : Type*} [NormedAddCommGroup X]

/-- The supremum over positive radii of the infima of `f` on open balls centered at `x`. -/
noncomputable def ballInfEnvelope (f : X → EReal) (x : X) : EReal :=
  ⨆ (ε : {r : ℝ // 0 < r}), ⨅ (w : {w : X // ‖w - x‖ < ε.1}), f w.1

/-- The infimum over positive radii of the suprema of `f` on open balls centered at `x`. -/
noncomputable def ballSupEnvelope (f : X → EReal) (x : X) : EReal :=
  ⨅ (ε : {r : ℝ // 0 < r}), ⨆ (w : {w : X // ‖w - x‖ < ε.1}), f w.1

/-- The lower ball envelope lies below the function at the center of the balls. -/
theorem ballInfEnvelope_le (f : X → EReal) (x : X) : ballInfEnvelope f x ≤ f x := by
  unfold ballInfEnvelope
  refine iSup_le fun ε => ?_
  exact iInf_le (fun w : {w : X // ‖w - x‖ < ε.1} => f w.1)
    ⟨x, by simpa using ε.2⟩

/-- The upper ball envelope lies above the function at the center of the balls. -/
theorem le_ballSupEnvelope (f : X → EReal) (x : X) : f x ≤ ballSupEnvelope f x := by
  unfold ballSupEnvelope
  refine le_iInf fun ε => ?_
  exact le_iSup (fun w : {w : X // ‖w - x‖ < ε.1} => f w.1)
    ⟨x, by simpa using ε.2⟩

/-- A lower semicontinuous extended-real function is fixed by the lower ball envelope. -/
theorem ballInfEnvelope_eq_self_of_lowerSemicontinuous {f : X → EReal}
    (hf : LowerSemicontinuous f) : ballInfEnvelope f = f := by
  funext x
  apply le_antisymm (ballInfEnvelope_le f x)
  refine (EReal.le_of_forall_lt_iff_le (x := ballInfEnvelope f x) (y := f x)).1 ?_
  intro z hz
  by_contra hzx
  have hx : x ∈ f ⁻¹' Set.Ioi (z : EReal) := lt_of_not_ge hzx
  rw [lowerSemicontinuous_iff_isOpen_preimage] at hf
  obtain ⟨δ, hδ, hBall⟩ := Metric.isOpen_iff.mp (hf (z : EReal)) x hx
  let ε : {r : ℝ // 0 < r} := ⟨δ, hδ⟩
  have hLocal : (z : EReal) ≤ ⨅ w : {w : X // ‖w - x‖ < ε.1}, f w.1 := by
    refine le_iInf fun w => ?_
    have hw : w.1 ∈ Metric.ball x δ := by
      simpa [Metric.mem_ball, dist_eq_norm, ε] using w.2
    have hzw : (z : EReal) < f w.1 := hBall hw
    exact hzw.le
  have hBallLe : (⨅ w : {w : X // ‖w - x‖ < ε.1}, f w.1) ≤ ballInfEnvelope f x := by
    unfold ballInfEnvelope
    exact le_iSup (fun r : {r : ℝ // 0 < r} => ⨅ w : {w : X // ‖w - x‖ < r.1}, f w.1) ε
  exact (not_lt_of_ge (hLocal.trans hBallLe)) hz

end ERealFunction
