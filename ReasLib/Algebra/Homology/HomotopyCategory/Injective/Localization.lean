/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.HomotopyCategory.Bounded.Functor
public import ReasLib.Algebra.Homology.HomotopyCategory.Injective.Resolution
public import ReasLib.CategoryTheory.Pretriangulated.Functor.TriangulatedStructure
public import Mathlib.CategoryTheory.Localization.Predicate
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Localizing Functorial Injective Resolutions

This leaf is independent of a particular derived-category model. It records
that a functorial bounded-below injective resolution inverts quasi-isomorphisms
and gives the resulting equivalence criterion for any localization at them.
-/

open CategoryTheory
open CategoryTheory.MorphismProperty

universe v₃ v₂ w u₂ v u

namespace CategoryTheory.HomotopyCategory.Plus.InjectiveResolutionFunctor

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]

/-- Stacks 05TN: the comparison from a functor on bounded-below homotopy objects to its
evaluation on injective representatives obtained from a lift of a functorial injective
resolution.  This construction is independent of a particular derived-category model and of
any additive or triangulated structure on the target. -/
@[stacks 05TN]
noncomputable def liftComparison
    {D : Type w} [Category.{v₂} D] {E : Type u₂} [Category.{v₃} E]
    (Q : HomotopyCategory.Plus 𝒜 ⥤ D)
    (J : HomotopyCategory.Plus.InjectiveResolutionFunctor 𝒜)
    (L : D ⥤ HomotopyCategory.Plus.Injective 𝒜)
    (hL : Localization.Lifting Q (HomotopyCategory.Plus.quasiIso 𝒜) J.toFunctor L)
    (G : HomotopyCategory.Plus 𝒜 ⥤ E) :
    G ⟶ Q ⋙ L ⋙ HomotopyCategory.Plus.Injective.ι 𝒜 ⋙ G :=
  Functor.whiskerRight J.ι G ≫
    (Functor.associator J.toFunctor (HomotopyCategory.Plus.Injective.ι 𝒜) G).hom ≫
      (Functor.isoWhiskerRight hL.iso.symm
        (HomotopyCategory.Plus.Injective.ι 𝒜 ⋙ G)).hom ≫
        (Functor.associator Q L (HomotopyCategory.Plus.Injective.ι 𝒜 ⋙ G)).hom

section Triangulated

variable {D : Type w} [Category.{v₂} D]
  [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

end Triangulated

end CategoryTheory.HomotopyCategory.Plus.InjectiveResolutionFunctor
