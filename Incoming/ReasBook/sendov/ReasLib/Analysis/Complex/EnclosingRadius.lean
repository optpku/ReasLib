/-
Authors: Chengliang Tan
Released under Apache 2.0 license as described in the file LICENSE.
Formalization tool: Quokka.
-/
module

public import ReasLib.Analysis.Normed.EnclosingRadius
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.Order.Compact

/-!
# Enclosing radius in the complex plane

The enclosing radius of a complex set is expressed through norms of differences.
The finite-set results specialize to containment in closed disks in the complex plane.
-/

/- sendov | ReasLib.Analysis | HigherDerivativeSendov_2026.ReasLib.Analysis.Complex.EnclosingRadius -/
#check (_root_.Metric.enclosingRadius_eq_inf_norm :
  ∀ Z : Set ℂ, Metric.enclosingRadius Z =
    sInf (Set.range (fun c : ℂ ↦ sSup ((fun z : ℂ ↦ ‖z - c‖) '' Z))))

#check (_root_.Metric.enclosingRadius : Set ℂ → ℝ)

#check (_root_.Metric.enclosingRadius_nonneg :
  ∀ (Z : Set ℂ) (_ : Z.Finite) (_ : Z.Nonempty), 0 ≤ Metric.enclosingRadius Z)

#check (_root_.Metric.enclosingRadius_exists_center :
  ∀ (Z : Set ℂ) (_ : Z.Finite) (_ : Z.Nonempty),
    ∃ c : ℂ, sSup ((fun z : ℂ ↦ ‖z - c‖) '' Z) = Metric.enclosingRadius Z)

#check (_root_.Metric.enclosingRadius_le_iff :
  ∀ (Z : Set ℂ) (_ : Z.Finite) (_ : Z.Nonempty) (r : ℝ),
    Metric.enclosingRadius Z ≤ r ↔ ∃ c : ℂ, Z ⊆ Metric.closedBall c r)

#check (_root_.Metric.enclosingRadius_fourPoints :
  ∀ w2 w3 w4 : ℂ, Metric.enclosingRadius {0, w2, w3, w4} =
    sInf (Set.range (fun c : ℂ ↦
      max ‖c‖ (max ‖w2 - c‖ (max ‖w3 - c‖ ‖w4 - c‖)))))
