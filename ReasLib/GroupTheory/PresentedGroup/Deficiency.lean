module

public import Mathlib.SetTheory.Cardinal.Finite
public import ReasLib.Algebra.Group.FreeGroup.Basis
public import ReasLib.GroupTheory.PresentedGroup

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
