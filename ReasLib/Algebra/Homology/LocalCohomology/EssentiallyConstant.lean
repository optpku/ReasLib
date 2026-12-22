/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.LocalCohomology
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import ReasLib.CategoryTheory.InverseSystem.MittagLeffler
public import ReasLib.CategoryTheory.Filtered.EssentiallyConstant.Presentation
public import ReasLib.CategoryTheory.InverseSystem.Sequential.FGModuleCat
public import ReasLib.CategoryTheory.Filtered.EssentiallyConstant.Diagram

/-!
# Comparing local cohomology with a sequential inverse limit

Let `A` be a commutative local ring and `N` a sequential inverse system of
finitely generated `A`-modules. A map from an `A`-module `M` to the inverse limit of
`N` gives a cone over `N` with vertex `M`. Applying local cohomology in degree `i`
with support in the maximal ideal gives `localCohomology.inverseSystemCone`.
By the universal property of the limit, this cone induces
`localCohomology.limitComparison` from the local cohomology of `M` to the inverse
limit of the local cohomology modules of the terms of `N`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace localCohomology

/-- The cone induced by a map from a module to the inverse limit of a sequential system,
after applying local cohomology supported at the maximal ideal. -/
noncomputable def inverseSystemCone
    (A : Type u) [CommRing A] [IsLocalRing A] (M : ModuleCat.{u} A)
    (N : SequentialInverseSystem (FGModuleCat.{u} A))
    (f : M ⟶ limit (N ⋙ (ModuleCat.isFG A).ι)) (i : ℕ) :
    Cone (N ⋙ (ModuleCat.isFG A).ι ⋙
      localCohomology (IsLocalRing.maximalIdeal A) i) :=
  (localCohomology (IsLocalRing.maximalIdeal A) i).mapCone
    ((limit.cone (N ⋙ (ModuleCat.isFG A).ι)).extend f)

/-- The comparison morphism from the local cohomology of a module to the inverse limit of
the local cohomology of a sequential system. -/
noncomputable def limitComparison
    (A : Type u) [CommRing A] [IsLocalRing A] (M : ModuleCat.{u} A)
    (N : SequentialInverseSystem (FGModuleCat.{u} A))
    (f : M ⟶ limit (N ⋙ (ModuleCat.isFG A).ι)) (i : ℕ) :
    (localCohomology (IsLocalRing.maximalIdeal A) i).obj M ⟶
      limit (N ⋙ (ModuleCat.isFG A).ι ⋙
        localCohomology (IsLocalRing.maximalIdeal A) i) :=
  limit.lift _ (inverseSystemCone A M N f i)

end localCohomology
