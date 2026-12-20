/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.RingTheory.DirectLimit.Algebra.Approximation
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Limit computations for directed algebra approximations

This leaf owns the bundled and pointwise formulas for the canonical maps from
approximation stages to the two limiting rings, together with their scalar
tower and stage-map naturality properties.
-/

@[expose] public section

universe u v w

noncomputable section

namespace Ring.DirectLimit.Algebra.Approximation.Hom

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
variable {f : R →+* S}

/-- The canonical map from a source stage to the limiting target ring.  This
map is the stage map followed by the target direct-limit comparison. -/
@[stacks 00R0 "directed ring-hom approximation limit"]
noncomputable def mapToLimit (A : Hom f) (i : A.index) : A.source i →+* S :=
  (A.targetToLimit i).comp (A.map i)

/-- The stagewise approximation maps commute with source and target
transitions as an equality of ring homomorphisms.  This bundled form is the
naturality square needed when composing further direct-limit maps. -/
@[stacks 00R0 "directed ring-hom approximation limit"]
theorem map_comp_sourceMap (A : Hom f) {i j : A.index} (h : i ≤ j) :
    (A.map j).comp (A.sourceMap i j h) =
      (A.targetMap i j h).comp (A.map i) := A.map_comm h

end Ring.DirectLimit.Algebra.Approximation.Hom
