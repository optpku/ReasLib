/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.SliceClosure
public import ReasLib.Data.EReal.WeightedExtrema

/-!
# Negation and partial closure of bifunctions

Swapping the arguments of an extended-real bifunction and negating its values
turns concave closure in the first variable into convex closure in the second.
Negation exchanges the infima and suprema in the two local ball envelopes.
-/

@[expose] public section

/-- After swapping the variables and negating the bifunction, the
convex closure in the second variable becomes the negative of the original concave closure in
the first variable. -/
lemma Bifunction.convexClosureInSecond_swap_neg
    {m n : ℕ} {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (u : Fin m → ℝ) (v : Fin n → ℝ) :
    Bifunction.convexClosureInSecond (fun v' u' => -K u' v') v u = -Bifunction.concaveClosureInFirst K u v := by
  -- Unfold the two coordinatewise closures and apply the generic two-layer identity to the
  -- swapped family of local sections.
  unfold Bifunction.convexClosureInSecond Bifunction.concaveClosureInFirst ERealFunction.ballInfEnvelope ERealFunction.ballSupEnvelope
  simpa using
    EReal.iSup_iInf_eq_neg_iInf_iSup_neg
      (fun (ε : {ε : ℝ // 0 < ε})
        (w : {w : Fin m → ℝ // ‖w - u‖ < ε.1}) => -K w.1 v)
