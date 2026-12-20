/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Stalk.Skyscraper
import Mathlib.Tactic.CrossRefAttribute

/-!
# Scalar extension and stalks of module presheaves

This file owns the comparison between the stalk of `PresheafOfModules.pullback` and extension of
scalars on the stalk.  The pullback functor itself remains the mathlib owner.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Presheaf Opposite TopCat TopologicalSpace
open scoped ChangeOfRings

noncomputable section

universe u

namespace TopCat.Presheaf

/- At the presheaf level, `PresheafOfModules.pullback` is extension of scalars; at the stalk
level, `ModuleCat.extendScalars` is tensor product. The comparison morphism below identifies
these two constructions. -/

/-- The underlying stalk map induced by a morphism to a restricted-scalars presheaf module. -/
noncomputable abbrev stalkUnderlyingMapToRestricted
    {X : TopCat.{u}} {𝒪 𝒪' : X.Presheaf CommRingCat.{u}} (p : 𝒪 ⟶ 𝒪')
    {ℱ : PresheafOfModules (ringPresheafOfComm 𝒪)}
    {𝒢 : PresheafOfModules (ringPresheafOfComm 𝒪')}
    (φ : ℱ ⟶
      (PresheafOfModules.restrictScalars
        (commRingPresheafHomOverId p)).obj 𝒢) (x : X) :
    TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) ℱ.presheaf x →
      TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) 𝒢.presheaf x :=
  (stalkFunctor Ab x).map
    ((PresheafOfModules.toPresheaf (ringPresheafOfComm 𝒪)).map φ)

/- Proof strategy: unfold `stalkUnderlyingMapToRestricted` and use that
`(stalkFunctor Ab x).map` is a morphism in `AddCommGrpCat`; its underlying additive homomorphism
preserves addition by `map_add`. -/

/- Proof strategy: represent `r` and `m` by germs on a common neighborhood using
`TopCat.Presheaf.exists_germ_eq`, apply the sectionwise linearity of `φ.app`, and finish with
`PresheafOfModules.germ_smul` and naturality of the stalk functor along `p`. -/

end TopCat.Presheaf
