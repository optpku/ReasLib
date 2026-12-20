/-
Copyright (c) 2025 Yifan Bai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, fixed-point-iterations-in-lean, Yifan Bai
Source: https://github.com/TTony2019/fixed-point-iterations-in-lean
-/

module

public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Nonexpansive maps in metric spaces

A map is strictly nonexpansive if it strictly decreases the extended distance between distinct
inputs. In pseudometric spaces this is equivalent to strict decrease of the real distance.
Maps with Lipschitz constant one satisfy the corresponding weak distance bounds.
-/

@[expose] public section

variable {α β : Type*}

section PseudoEMetricSpace

variable [PseudoEMetricSpace α] [PseudoEMetricSpace β] {T : α → β}

/-- A map between pseudoemetric spaces is strictly nonexpansive if it strictly decreases
the extended distance between every pair of distinct inputs. -/
def StrictlyNonexpansive (T : α → β) : Prop :=
  ∀ x y, x ≠ y → edist (T x) (T y) < edist x y

/-- A map with Lipschitz constant one does not increase extended distances. -/
theorem LipschitzWith.edist_le_of_one (h : LipschitzWith 1 T) (x y : α) :
    edist (T x) (T y) ≤ edist x y := by
  simpa only [ENNReal.coe_one, one_mul] using h.edist_le_mul x y

/-- A strictly nonexpansive map decreases the extended distance between distinct inputs. -/
theorem StrictlyNonexpansive.edist_lt (h : StrictlyNonexpansive T) (x y : α) (hxy : x ≠ y) :
    edist (T x) (T y) < edist x y :=
  h x y hxy

end PseudoEMetricSpace

section PseudoMetricSpace

variable [PseudoMetricSpace α] [PseudoMetricSpace β] {T : α → β}

/-- A map with Lipschitz constant one does not increase distances. -/
theorem LipschitzWith.dist_le_of_one (h : LipschitzWith 1 T) (x y : α) :
    dist (T x) (T y) ≤ dist x y := by
  simpa only [NNReal.coe_one, one_mul] using h.dist_le_mul x y

/-- A map with Lipschitz constant one on `D` does not increase distances between points of
`D`. -/
theorem LipschitzOnWith.dist_le_of_one {D : Set α} (h : LipschitzOnWith 1 T D) (x y : α)
    (hx : x ∈ D) (hy : y ∈ D) : dist (T x) (T y) ≤ dist x y := by
  simpa only [NNReal.coe_one, one_mul] using h.dist_le_mul x hx y hy

/-- Between pseudometric spaces, strict nonexpansiveness is equivalent to strict decrease
of real distance between distinct inputs. -/
theorem strictlyNonexpansive_iff_dist_lt (T : α → β) :
    StrictlyNonexpansive T ↔ ∀ x y, x ≠ y → dist (T x) (T y) < dist x y := by
  simp only [StrictlyNonexpansive, edist_nndist, dist_nndist]
  norm_cast

/-- A strictly nonexpansive map decreases the real distance between distinct inputs. -/
theorem StrictlyNonexpansive.dist_lt (h : StrictlyNonexpansive T) (x y : α) (hxy : x ≠ y) :
    dist (T x) (T y) < dist x y :=
  (strictlyNonexpansive_iff_dist_lt T).1 h x y hxy

end PseudoMetricSpace
