/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.RingHom.PowerImage
public import ReasLib.RingTheory.RingHom.PowerImage.Surjective

/-!
# Prime-power and scalar-image generation

The predicates in this file are properties of a ring homomorphism, rather than
properties owned by a particular Stacks chapter.  The arithmetic and residue-field
criteria are exposed as small reusable statements so later chapters can import this
leaf directly.

@stack 0BRA
-/

@[expose] public section

universe u v

namespace RingHom

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

namespace PowerGeneration

/-- Elements satisfying the positive prime-power and scalar-image condition for a
ring homomorphism `f`. -/
@[stacks 0BRA "prime-power and scalar-image generators"]
def generators
    (f : R →+* S) (p : ℕ) : Set S :=
  {x : S |
    ∃ n : ℕ, 0 < n ∧ x ^ (p ^ n) ∈ f.range ∧ p ^ n • x ∈ f.range}

/-- The target is generated as an algebra by elements whose positive `p`-power and
corresponding scalar multiple both lie in the image of `f`. -/
@[stacks 0BRA]
abbrev IsGenerated
    (f : R →+* S) (p : ℕ) : Prop :=
  RingHom.IsGeneratedBy f (generators f p)

end PowerGeneration

end RingHom
