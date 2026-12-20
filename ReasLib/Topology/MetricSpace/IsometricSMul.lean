/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.Data.List.Induction

/-!
# Displacement under successive isometric scalar actions

Applying a finite list of scalars in order in a pseudometric space displaces
a point by at most the sum of the individual displacements measured at the
original point. The estimate follows by the triangle inequality and the fact
that each scalar preserves distances.

## References

* Roger C. Lyndon and Paul E. Schupp, *Combinatorial Group Theory*, Chapter 3.
-/

set_option autoImplicit false

universe u v

namespace IsIsometricSMul

variable {G : Type u} {V : Type v} [PseudoMetricSpace V] [SMul G V]
variable [IsIsometricSMul G V]

/-- Under an isometric scalar action on a pseudometric space, the displacement of a point
after applying a list of scalars in order is at most the sum of the individual scalar
displacements, each measured at the original point. -/
public theorem dist_foldl_le_sum (v : V) (gs : List G) :
    dist v (gs.foldl (fun x g ↦ g • x) v) ≤ (gs.map fun g ↦ dist v (g • v)).sum := by
  induction gs using List.reverseRecOn with
  | nil =>
      simp
  | append_singleton hs g ih =>
    calc
      dist v ((hs ++ [g]).foldl (fun x g ↦ g • x) v)
          = dist v (g • (hs.foldl (fun x h ↦ h • x) v)) := by
              simp [List.foldl_append]
      _ ≤ dist v (g • v) + dist (g • v) (g • (hs.foldl (fun x g ↦ g • x) v)) := by
            simpa using dist_triangle v (g • v) (g • (hs.foldl (fun x g ↦ g • x) v))
      _ = dist v (g • v) + dist v (hs.foldl (fun x g ↦ g • x) v) := by
            simp
      _ ≤ dist v (g • v) + (hs.map fun h ↦ dist v (h • v)).sum := by
            simpa [add_comm] using add_le_add_left ih (dist v (g • v))
      _ = ((hs ++ [g]).map fun h ↦ dist v (h • v)).sum := by
            simp [List.map_append, add_comm]

end IsIsometricSMul
