/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Extension.Cotangent.Surjective

/-!
# Conormal Maps of Formally Smooth Presentations

For a presentation `P : Algebra.Extension R S`, this leaf identifies the
canonical conormal module of a surjective base map with the left end of the
presentation cotangent complex.  The map, exactness, and endpoint properties
are exposed separately so users need not choose a short-complex packaging.
-/

@[expose] public section

namespace Algebra.Extension.Conormal

universe u v w

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- Tag `06A9`: formal smoothness of a presentation identifies its first cotangent homology
with the canonical conormal module of a surjective `R`-algebra map to its target. -/
@[stacks 06A9 "conormal presentation homology equivalence"]
noncomputable def h1Equiv
    (P : Extension.{w} R S) [Algebra.FormallySmooth R P.Ring]
    (hRS : Function.Surjective (algebraMap R S)) :
    P.H1Cotangent ≃ₗ[S] (Extension.ofSurjective (Algebra.ofId R S) hRS).Cotangent :=
  P.equivH1CotangentOfFormallySmooth.trans (Algebra.H1Cotangent.equivOfSurjective hRS)

/-- Tag `06A9`: the conormal map obtained from a formally smooth presentation and a surjective
base map to its target. -/
@[stacks 06A9 "formally smooth presentation conormal map"]
noncomputable def map
    (P : Extension.{w} R S) [Algebra.FormallySmooth R P.Ring]
    (hRS : Function.Surjective (algebraMap R S)) :
    (Extension.ofSurjective (Algebra.ofId R S) hRS).Cotangent →ₗ[S] P.Cotangent :=
  P.h1Cotangentι ∘ₗ (h1Equiv P hRS).symm.toLinearMap

end Algebra.Extension.Conormal
