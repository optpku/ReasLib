/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap52.Situation_52_16_1
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.Quasicoherent
public import Mathlib.RingTheory.Length

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u v

namespace AlgebraicGeometry

namespace AffineAlgebraizationSetup

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

/-- The punctured closed fiber `U₀ = X₀ ×_X U` in an affine algebraization setup. -/
abbrev U₀ (S : AffineAlgebraizationSetup A) : S.Y.Opens :=
  S.y ⁻¹ᵁ S.U

end AffineAlgebraizationSetup

/-- The affine-local setup for coherent triples: a Noetherian local ring `A` and a regular
element `f` in its maximal ideal. The associated `AffineAlgebraizationSetup` has
`I = (f)` and `a` equal to the maximal ideal, so its schemes and opens are `X`, `X₀`, `U`,
and `U₀`. -/
structure CoherentTripleSetup.{w} (A : Type w)
    [CommRing A] [IsLocalRing A] [IsNoetherianRing A] where
  /-- The equation cutting out the closed fiber. -/
  f : A
  /-- The element `f` lies in the maximal ideal. -/
  f_mem_maximalIdeal : f ∈ IsLocalRing.maximalIdeal A
  /-- The element `f` is a nonzerodivisor. -/
  f_regular : IsRegular f

namespace CoherentTripleSetup

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

/-- Construct the affine-local setup from its regular element and source hypotheses. -/
def ofElement (f : A) (f_mem_maximalIdeal : f ∈ IsLocalRing.maximalIdeal A)
    (f_regular : IsRegular f) : CoherentTripleSetup A :=
  { f := f
    f_mem_maximalIdeal := f_mem_maximalIdeal
    f_regular := f_regular }

end CoherentTripleSetup

namespace CoherentTripleSetup

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

end CoherentTripleSetup

namespace CoherentTriple

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
variable {S : CoherentTripleSetup A}

namespace Comparison

end Comparison

end CoherentTriple

namespace CoherentTriple.Comparison

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
variable {S : CoherentTripleSetup A} 

end CoherentTriple.Comparison

end AlgebraicGeometry
