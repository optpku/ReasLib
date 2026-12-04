/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseControls.SlowGraph

/-!
# Limit of the normalized DFP slow-graph path

The specified expansions for the shape and high-eigenvalue coordinates,
with fifth-order remainders, imply that `(ε, p ε, h ε)` tends to the
base state `(0, 2, 1)` as `ε` tends to zero. The limit lemma accepts the
two coordinate functions and their asymptotic hypotheses directly by
assembling them into a `DFP.TwoLeg.SlowGraph`.
-/

public section

noncomputable section

open Filter
open scoped Asymptotics Topology

namespace DFP.TwoPhaseOrbit

/-- The fifth-order slow-graph remainders force the parameter path to converge
to the canceled base state `(0, 2, 1)`. This is the unbundled compatibility
wrapper for `DFP.TwoLeg.SlowGraph.path_tendsto`. -/
theorem slowGraphPath_tendsto (p h : ℝ → ℝ)
    (h_pJet : (fun ε : ℝ ↦
      p ε - (2 + (198 / 5) * ε ^ 3 - (9 / 5) * ε ^ 4)) =O[𝓝 0]
        (fun ε : ℝ ↦ ε ^ 5))
    (h_hJet : (fun ε : ℝ ↦ h ε - (1 + 8 * ε ^ 3)) =O[𝓝 0]
      (fun ε : ℝ ↦ ε ^ 5)) :
    Tendsto (fun ε : ℝ ↦ (ε, p ε, h ε)) (𝓝 0)
      (𝓝 ((0, 2, 1) : ℝ × ℝ × ℝ)) := by
  let graph := DFP.TwoLeg.SlowGraph.ofAsymptotics p h h_pJet h_hJet
  have hpath : graph.path = fun ε : ℝ ↦ (ε, p ε, h ε) := by
    funext ε
    rw [DFP.TwoLeg.SlowGraph.path_apply]
    simp only [graph, DFP.TwoLeg.SlowGraph.ofAsymptotics_shape,
      DFP.TwoLeg.SlowGraph.ofAsymptotics_high]
  rw [← hpath]
  exact graph.path_tendsto

end DFP.TwoPhaseOrbit
