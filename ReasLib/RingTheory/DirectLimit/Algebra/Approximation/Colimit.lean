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
# Colimit maps of directed algebra approximations

This leaf names the map between the source and target direct limits induced by
a directed ring-hom approximation.  Its bundled and pointwise computation
laws let consumers use the approximation without rebuilding
`Ring.DirectLimit.map` and its compatibility proof.
-/

@[expose] public section

universe u v w

noncomputable section

namespace Ring.DirectLimit.Algebra.Approximation.Hom

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
variable {f : R →+* S}

/-- The map between the two direct limits induced by the stagewise maps of an
approximation. -/
@[stacks 00R0 "directed approximation colimit map"]
noncomputable def colimitMap (A : Hom f) :
    Ring.DirectLimit A.source (fun i j h ↦ A.sourceMap i j h) →+*
      Ring.DirectLimit A.target (fun i j h ↦ A.targetMap i j h) :=
  Ring.DirectLimit.map A.map (fun _ _ h ↦ A.map_comm h)

end Ring.DirectLimit.Algebra.Approximation.Hom
