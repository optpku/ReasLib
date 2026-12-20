/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Cover.Standard
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation

/-!
# Covering families for standard scheme topologies

`Scheme.StandardCovering` expresses when an indexed family of morphisms to a
scheme is a cover. Every point of the target must lie in the image of some member.
The Zariski, étale, smooth and syntomic cases require each member to be an open
immersion, étale, smooth or syntomic, respectively. The fppf case requires each
member to be flat and of finite presentation.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.Scheme

/-- A family of scheme morphisms is a standard covering when it jointly covers
the target and each member is an open immersion, étale, smooth, syntomic, or
flat of finite presentation, according to the selected topology. -/
def StandardCovering {T : Scheme.{u}} (τ : StandardTopology)
    {ι : Type v} (X : ι → Scheme.{u}) (f : ∀ i, X i ⟶ T) : Prop :=
  (∀ x : T, ∃ i, x ∈ Set.range (f i)) ∧
    ∀ i,
      match τ with
      | .zariski => IsOpenImmersion (f i)
      | .etale => Etale (f i)
      | .smooth => Smooth (f i)
      | .syntomic => Syntomic (f i)
      | .fppf => Flat (f i) ∧ Scheme.Hom.FinitePresentation (f i)

end AlgebraicGeometry.Scheme
