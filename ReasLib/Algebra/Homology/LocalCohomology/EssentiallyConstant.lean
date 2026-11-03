/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.LocalCohomology.MittagLeffler
public import ReasLib.CategoryTheory.Filtered.EssentiallyConstant.Diagram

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
