/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.Semicontinuity.BallEnvelope
import ReasLib.Data.EReal.WeightedExtrema

/-!
# Fixed points of the upper ball envelope

An upper semicontinuous extended-real function on a normed additive group is
fixed by the upper ball envelope. Every ball contains its center, giving one
inequality. For the other, any real number strictly above the function value
bounds the function from above on a sufficiently small ball.

The lower ball envelope, given by the supremum of the local ball infima,
is lower semicontinuous. Both ball envelopes are idempotent. The proof for
the upper envelope uses negation to exchange ball suprema and infima.
-/

@[expose] public section

namespace ERealFunction

variable {X : Type*} [NormedAddCommGroup X]

/-- An upper semicontinuous extended-real function is fixed by the upper ball envelope. -/
theorem ballSupEnvelope_eq_self_of_upperSemicontinuous {f : X → EReal}
    (hf : UpperSemicontinuous f) : ballSupEnvelope f = f := by
  funext x
  apply le_antisymm _ (le_ballSupEnvelope f x)
  by_contra! h
  obtain ⟨z, hxz, hz⟩ := EReal.lt_iff_exists_real_btwn.mp h
  obtain ⟨δ, hδ, hBall⟩ :=
    Metric.isOpen_iff.mp (hf.isOpen_preimage (z : EReal)) x hxz
  let ε : {r : ℝ // 0 < r} := ⟨δ, hδ⟩
  have hLocal : (⨆ w : {w : X // ‖w - x‖ < ε.1}, f w.1) ≤ (z : EReal) := by
    refine iSup_le fun w => ?_
    have hw : w.1 ∈ Metric.ball x δ := by
      simpa [Metric.mem_ball, dist_eq_norm, ε] using w.2
    exact le_of_lt (hBall hw)
  have hBound : ballSupEnvelope f x ≤ ⨆ w : {w : X // ‖w - x‖ < ε.1}, f w.1 :=
    iInf_le (fun r : {r : ℝ // 0 < r} => ⨆ w : {w : X // ‖w - x‖ < r.1}, f w.1) ε
  exact (not_lt_of_ge (hBound.trans hLocal)) hz

/-- The supremum of the local open-ball infima is lower semicontinuous. -/
theorem lowerSemicontinuous_ballInfEnvelope (f : X → EReal) :
    LowerSemicontinuous (ballInfEnvelope f) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro a
  refine Metric.isOpen_iff.2 fun x hx => ?_
  change a < ballInfEnvelope f x at hx
  obtain ⟨ε, hε⟩ := lt_iSup_iff.mp hx
  refine ⟨ε.1 / 2, half_pos ε.2, ?_⟩
  intro y hy
  let η : {r : ℝ // 0 < r} := ⟨ε.1 / 2, half_pos ε.2⟩
  have hyx : ‖y - x‖ < η.1 := by
    simpa [Metric.mem_ball, dist_eq_norm, η] using hy
  have hLocal :
      (⨅ w : {w : X // ‖w - x‖ < ε.1}, f w.1) ≤
        ⨅ w : {w : X // ‖w - y‖ < η.1}, f w.1 := by
    refine le_iInf fun w => ?_
    have hw : ‖w.1 - x‖ < ε.1 := calc
      ‖w.1 - x‖ ≤ ‖w.1 - y‖ + ‖y - x‖ := by
        simpa only [dist_eq_norm] using dist_triangle w.1 y x
      _ < η.1 + η.1 := add_lt_add w.2 hyx
      _ = ε.1 := add_halves ε.1
    exact iInf_le (fun z : {z : X // ‖z - x‖ < ε.1} => f z.1) ⟨w.1, hw⟩
  change a < ballInfEnvelope f y
  exact hε.trans_le (hLocal.trans (le_iSup
    (fun r : {r : ℝ // 0 < r} => ⨅ w : {w : X // ‖w - y‖ < r.1}, f w.1) η))

/-- Applying the lower ball envelope twice gives the same function as applying it once. -/
theorem ballInfEnvelope_idempotent (f : X → EReal) :
    ballInfEnvelope (ballInfEnvelope f) = ballInfEnvelope f :=
  ballInfEnvelope_eq_self_of_lowerSemicontinuous (lowerSemicontinuous_ballInfEnvelope f)

/-- Applying the upper ball envelope twice gives the same function as applying it once. -/
theorem ballSupEnvelope_idempotent (f : X → EReal) :
    ballSupEnvelope (ballSupEnvelope f) = ballSupEnvelope f := by
  have hDual (g : X → EReal) (x : X) :
      ballInfEnvelope (fun w => -g w) x = -ballSupEnvelope g x := by
    unfold ballInfEnvelope ballSupEnvelope
    simpa only [neg_neg] using EReal.iSup_iInf_eq_neg_iInf_iSup_neg
      (fun (r : {r : ℝ // 0 < r}) (w : {w : X // ‖w - x‖ < r.1}) => -g w.1)
  have hNeg : (fun x => -ballSupEnvelope f x) = ballInfEnvelope (fun w => -f w) :=
    funext fun x => (hDual f x).symm
  funext x
  have h := hDual (ballSupEnvelope f) x
  rw [hNeg, ballInfEnvelope_idempotent, hDual] at h
  simpa only [neg_neg] using congrArg (fun t : EReal => -t) h.symm

end ERealFunction
