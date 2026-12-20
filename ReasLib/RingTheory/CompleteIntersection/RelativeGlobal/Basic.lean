/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Extension.Presentation.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Relative Global Complete Intersections

This module owns the presentation-level and intrinsic definitions of relative
global complete intersections.
-/

universe u v

namespace Algebra

namespace Presentation

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable {n c : ℕ}

/-- A finite presentation `P : R[x₁, ..., xₙ] ⟶ S` is a relative global complete
intersection presentation when the number of relations is at most the number
of generators and every nonempty fiber has the expected Krull dimension. -/
@[stacks 00SP "relative global complete intersection presentation"]
def IsRelativeGlobalCompleteIntersection (P : Algebra.Presentation R S (Fin n) (Fin c)) : Prop :=
  c ≤ n ∧
    ∀ p : PrimeSpectrum R,
      Nonempty (PrimeSpectrum (p.asIdeal.Fiber S)) →
        ringKrullDim (p.asIdeal.Fiber S) = P.dimension

end Presentation

/-- An `R`-algebra `S` is a relative global complete intersection when it
admits a finite presentation whose relation count is at most its generator
count and whose nonempty fibers have the expected Krull dimension. -/
@[stacks 00SP]
class IsRelativeGlobalCompleteIntersection (R : Type u) (S : Type v) [CommRing R] [CommRing S]
    [Algebra R S] : Prop where
  /-- A finite presentation satisfying the relative global complete intersection condition. -/
  exists_presentation :
    ∃ (n c : ℕ) (P : Algebra.Presentation R S (Fin n) (Fin c)),
      P.IsRelativeGlobalCompleteIntersection

section

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

end

end Algebra
