/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.CommRing
public import ReasLib.RingTheory.Kaehler.DeRham.Map
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Restriction
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.CategoryTheory.CommSq
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Functoriality of presheaf de Rham complexes

A commutative square of commutative-ring presheaves induces a morphism from
the source de Rham complex to the scalar restriction of the target complex.
The construction is objectwise the corresponding algebraic map.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe u v

namespace PresheafOfModules.DeRham

variable {C : Type u} [Category.{v} C]
variable {O₁ O₂ O₁' O₂' : Cᵒᵖ ⥤ CommRingCat.{max u v}}
variable {a : O₁ ⟶ O₁'} {φ : O₁ ⟶ O₂} {φ' : O₁' ⟶ O₂'} {b : O₂ ⟶ O₂'}

/-- Evaluation turns a commutative square of ring presheaves into a
commutative square of section rings. -/
@[stacks 0FKQ "sectionwise square for presheaf de Rham maps"]
theorem square_app (sq : CommSq a φ φ' b) (X : Cᵒᵖ) :
    CommSq (a.app X) (φ.app X) (φ'.app X) (b.app X) :=
  ⟨congrArg (fun f : O₁ ⟶ O₂' ↦ f.app X) sq.w⟩

/-- Restriction of cochain complexes of module presheaves along the upper
horizontal map. -/
@[stacks 0FKQ "restriction for presheaf de Rham complexes"]
abbrev complexRestriction (a : O₁ ⟶ O₁') :=
  (restrictAlongCommRing a).mapHomologicalComplex (up ℕ)

/-- The identity square on a morphism of commutative-ring presheaves. -/
@[stacks 0FKQ "identity square for presheaf de Rham maps"]
theorem idSquare (φ : O₁ ⟶ O₂) :
    CommSq (𝟙 O₁) φ φ (𝟙 O₂) := ⟨by simp⟩

namespace Restriction

/-- The canonical comparison from the identity functor to restriction along an identity
commutative-ring-presheaf morphism. -/
@[stacks 0FKQ "identity restriction for presheaf de Rham maps"]
noncomputable def idIso (O : Cᵒᵖ ⥤ CommRingCat.{max u v}) :
    (𝟭 (PresheafOfModules (ringPresheaf O)) :
        PresheafOfModules (ringPresheaf O) ⥤
          PresheafOfModules (ringPresheaf O)) ≅
      restrictAlongCommRing (𝟙 O) :=
  PresheafOfModules.Restriction.idIso (ringPresheaf O)

/-- The canonical comparison from two successive square restrictions to restriction along
their composite. -/
@[stacks 0FKQ "composition restriction for presheaf de Rham maps"]
noncomputable def compIso
    {O₁'' : Cᵒᵖ ⥤ CommRingCat.{max u v}}
    (a : O₁ ⟶ O₁') (a' : O₁' ⟶ O₁'') :
    restrictAlongCommRing a' ⋙ restrictAlongCommRing a ≅ restrictAlongCommRing (a ≫ a') :=
  PresheafOfModules.Restriction.compIso
    (presheafStructureMap a) (presheafStructureMap a')

namespace Complex

/-- The complex-level comparison from the identity functor to restriction along an identity
commutative-ring-presheaf morphism. -/
@[stacks 0FKQ "identity restriction for presheaf de Rham complexes"]
noncomputable def idIso
    (O : Cᵒᵖ ⥤ CommRingCat.{max u v}) :
    (𝟭 (CochainComplex (PresheafOfModules (ringPresheaf O)) ℕ)) ≅
      complexRestriction (𝟙 O) :=
  (Functor.mapHomologicalComplexIdIso
      (PresheafOfModules (ringPresheaf O)) (up ℕ)).symm ≪≫
    NatIso.mapHomologicalComplex (Restriction.idIso O) (up ℕ)

/-- The complex-level comparison from two successive square restrictions to restriction along
their composite. -/
@[stacks 0FKQ "composition restriction for presheaf de Rham complexes"]
noncomputable def compIso
    {O₁'' : Cᵒᵖ ⥤ CommRingCat.{max u v}}
    (a : O₁ ⟶ O₁') (a' : O₁' ⟶ O₁'') :
    complexRestriction a' ⋙ complexRestriction a ≅
      complexRestriction (a ≫ a') :=
  Functor.mapHomologicalComplexCompIso (Restriction.compIso a a') (up ℕ)

end Complex

end Restriction

end PresheafOfModules.DeRham
