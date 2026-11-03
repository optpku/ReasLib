/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.Topology.Opens.SectionComparison
public import ReasLib.Topology.Sheaf.CompactOpen.Intersection
public import ReasLib.Topology.Sheaf.OpenSubset

/-!
# Structure-sheaf sections on subsets

This module defines sections of the pullback of a scheme's structure sheaf to an arbitrary
subset, together with the algebra structure induced by a morphism to an affine scheme.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

/-- The ring of sections of the restricted structure sheaf on a subset `E` of a scheme `X`. -/
abbrev subsetSectionsRing (X : Scheme.{u}) (E : Set X) : CommRingCat.{u} :=
  TopCat.Sheaf.CompactOpen.Intersection.target E X.sheaf

/-- `subsetSectionsRing X E` is the value at the top open of the pullback of `X.sheaf` to
the subspace carried by `E`. -/
theorem subsetSectionsRing_def (X : Scheme.{u}) (E : Set X) :
    X.subsetSectionsRing E =
      ((TopCat.Sheaf.pullback CommRingCat (TopCat.subsetInclusion E)).obj X.sheaf).presheaf.obj
        (op (⊤ : TopologicalSpace.Opens (TopCat.subsetSpace E))) := by
  rfl

/-- Restriction from global sections of `X` to sections of its structure sheaf on `E`. -/
noncomputable def subsetRestriction (X : Scheme.{u}) (E : Set X) :
    Γ(X, ⊤) ⟶ X.subsetSectionsRing E :=
  (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat
    (TopCat.subsetInclusion E)).unit.app X.sheaf).1.app
      (op (⊤ : TopologicalSpace.Opens X)))

/-- The subset restriction is the adjunction-unit map on the top open followed by transport
along `Opens.map_top`. -/
theorem subsetRestriction_eq (X : Scheme.{u}) (E : Set X) :
    X.subsetRestriction E =
      (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat
          (TopCat.subsetInclusion E)).unit.app X.sheaf).1.app
            (op (⊤ : TopologicalSpace.Opens X))) ≫
        eqToHom (congrArg
          (fun U : TopologicalSpace.Opens (TopCat.subsetSpace E) ↦
            ((TopCat.Sheaf.pullback CommRingCat
              (TopCat.subsetInclusion E)).obj X.sheaf).presheaf.obj (op U))
          (Opens.map_top (TopCat.subsetInclusion E))) := by
  rfl

/-- For an open subset `U`, sections on its underlying subset agree with global sections of the
restricted open subscheme. -/
noncomputable def subsetSectionsRingIsoGlobalSectionsRingRestrict
    (X : Scheme.{u}) (U : X.Opens) :
    X.subsetSectionsRing (U : Set X) ≅ Scheme.globalSectionsRing (X.restrict U.isOpenEmbedding) :=
      (((TopCat.Sheaf.forget CommRingCat (TopCat.Opens.Subspace.space U)).mapIso
        ((U.isOpenEmbedding.sheafPullbackIso CommRingCat).app X.sheaf)).app
          (op ((Opens.map (TopCat.Opens.Subspace.inclusion U)).obj ⊤))) ≪≫
      X.presheaf.mapIso (eqToIso (congrArg op (by
        rw [Opens.map_top, TopologicalSpace.Opens.isOpenEmbedding_obj_top]))) ≪≫
      U.topIso.symm

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.Hom

variable {A : Type u} [CommRing A]
variable {X : Scheme.{u}}

/-- The ring map from an affine base to sections of the restricted structure sheaf on `E`. -/
noncomputable def subsetSectionsMap
    (q : X ⟶ Spec (CommRingCat.of A)) (E : Set X) :
    A →+* X.subsetSectionsRing E :=
  (((Scheme.ΓSpecIso (CommRingCat.of A)).inv) ≫ q.appTop ≫ X.subsetRestriction E).hom

/-- The affine-base map on subset sections is the composite of `ΓSpecIso`, `q.appTop`, and
restriction to the subset. -/
theorem subsetSectionsMap_eq_appTop
    (q : X ⟶ Spec (CommRingCat.of A)) (E : Set X) :
    subsetSectionsMap q E =
      (((Scheme.ΓSpecIso (CommRingCat.of A)).inv) ≫ q.appTop ≫ X.subsetRestriction E).hom := by
  rfl

/-- The `A`-algebra structure on subset sections induced by a morphism to `Spec A`. -/
noncomputable abbrev subsetSectionsAlgebra
    (q : X ⟶ Spec (CommRingCat.of A)) (E : Set X) :
    Algebra A (X.subsetSectionsRing E) :=
  (subsetSectionsMap q E).toAlgebra

/-- Subset sections bundled as an `A`-algebra through the chosen morphism to `Spec A`. -/
noncomputable def subsetSectionsAlg
    (q : X ⟶ Spec (CommRingCat.of A)) (E : Set X) : CommAlgCat A :=
  @CommAlgCat.of A _ (X.subsetSectionsRing E) _ (subsetSectionsAlgebra q E)

/-- Forgetting the bundled affine-base algebra recovers the intrinsic subset-section ring. -/
theorem subsetSectionsAlg_carrier
    (q : X ⟶ Spec (CommRingCat.of A)) (E : Set X) :
    (forget₂ (CommAlgCat A) CommRingCat).obj (subsetSectionsAlg q E) =
      X.subsetSectionsRing E := by
  rfl

/-- The structure map of the bundled subset-section algebra is `subsetSectionsMap`. -/
theorem subsetSectionsAlg_map
    (q : X ⟶ Spec (CommRingCat.of A)) (E : Set X) :
    algebraMap A (subsetSectionsAlg q E) = subsetSectionsMap q E := by
  rfl

end AlgebraicGeometry.Scheme.Hom
