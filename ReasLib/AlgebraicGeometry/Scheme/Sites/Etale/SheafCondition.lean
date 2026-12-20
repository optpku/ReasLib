/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.Sites.EqualizerSheafCondition

/-!
# The equalizer sheaf condition and singleton étale covers

For a family of arrows of schemes with pairwise pullbacks, the sheaf condition
identifies sections over the target with the equalizer of the two restriction
maps to the product of sections over all ordered pairwise overlaps. A single
morphism gives an étale cover precisely when it is étale and surjective on
underlying spaces.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Scheme.Etale

/-- A presheaf on schemes satisfies the sheaf condition for a family of morphisms
if and only if its restriction fork is an equalizer. The parallel maps have
target the product over all ordered pairs of indices, including diagonal pairs. -/
theorem sheafCondition {U : Scheme.{u}} {ι : Type v} [Small.{u} ι]
    {X : ι → Scheme.{u}} (φ : ∀ i, X i ⟶ U)
    [(Presieve.ofArrows X φ).HasPairwisePullbacks] (F : Scheme.{u}ᵒᵖ ⥤ Type u) :
    (Presieve.ofArrows X φ).IsSheafFor F ↔
      Nonempty (IsLimit (Fork.ofι (Equalizer.Presieve.Arrows.forkMap F X φ)
        (Equalizer.Presieve.Arrows.w F X φ))) :=
  Equalizer.Presieve.Arrows.sheaf_condition F X φ

/-- A singleton family is an étale cover exactly when its morphism is
surjective on underlying spaces and étale. -/
theorem singletonCover_iff {X S : Scheme.{u}} (f : X ⟶ S) :
    Presieve.singleton f ∈ Scheme.precoverage @Etale S ↔
      Function.Surjective f.base ∧ Etale f :=
  Scheme.singleton_mem_precoverage_iff @Etale f

end AlgebraicGeometry.Scheme.Etale
