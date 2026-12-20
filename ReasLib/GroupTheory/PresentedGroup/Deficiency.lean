/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.SetTheory.Cardinal.Finite
public import ReasLib.Algebra.Group.FreeGroup.Basis
public import ReasLib.GroupTheory.PresentedGroup

/-!
# Free bases at the deficiency of a presentation

The deficiency of a finite group presentation is its number of generators
minus its number of relators. `GroupPresentation.HasFreeBasisAtDeficiency`
expresses the existence of a subset of the defining generators of that size
whose images are distinct and form a free basis of the subgroup they generate.
The defining cardinality equation requires the number of generators to be
at least the number of relators.

## References

* Roger C. Lyndon and Paul E. Schupp, *Combinatorial Group Theory*, Chapter 2.
-/

@[expose] public section

universe u v

noncomputable section

namespace GroupPresentation

variable {G : Type u} [Group G] {X : Type v} {R : Set (FreeGroup X)}

/-- A chosen presentation of `G` has a free basis at deficiency if its generator type `X`
and relator set `R` are finite and some subset `X₀` of generators satisfies
`Nat.card R + Nat.card X₀ = Nat.card X`. The presentation maps `X₀` bijectively onto its
image in `G`, and that image is a free basis of the subgroup it generates. -/
def HasFreeBasisAtDeficiency (P : PresentedGroup R ≃* G) : Prop :=
  let gen : X → G := generatorImage P
  Finite X ∧
    Set.Finite R ∧
      ∃ X₀ : Set X,
        let Y : Set G := gen '' X₀
        Nat.card R + Nat.card X₀ = Nat.card X ∧
          Set.BijOn gen X₀ Y ∧
          IsFreeGroupBasis { g : Subgroup.closure Y | (g : G) ∈ Y }

end GroupPresentation
