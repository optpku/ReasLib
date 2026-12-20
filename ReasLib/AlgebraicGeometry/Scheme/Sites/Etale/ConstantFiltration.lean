/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Subobject.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.RelSeries
public import Mathlib.RingTheory.Noetherian.Defs
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Unibranch
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.Basic
public import ReasLib.CategoryTheory.Sites.LocallyConstant.Finite
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteEtaleDegree

/-!
# Constant successive quotients of étale module sheaves

For nested subobjects of an étale module sheaf, this module defines two conditions on
the cokernel of the inclusion. Over `ZMod ℓ` it can be required to be the constant
rank-one sheaf. Over a general commutative coefficient ring it can be required to be
constant with a finitely generated value. The module also provides inverse-image
abbreviations for both coefficient settings.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

section ZMod

variable {ℓ : ℕ}

/-- The constant étale sheaf of `F_ℓ`-vector spaces with value `ZMod ℓ`. -/
abbrev constantZModSheaf (T : Scheme.{u})
    [HasWeakSheafify T.smallEtaleTopology (ModuleCat (ZMod ℓ))] :
    Sheaf T.smallEtaleTopology (ModuleCat (ZMod ℓ)) :=
  (constantSheaf T.smallEtaleTopology (ModuleCat (ZMod ℓ))).obj
    (.of (ZMod ℓ) (ZMod ℓ))

/-- The constant rank-one module sheaf is the constant sheaf with value `ZMod ℓ`. -/
theorem constantZModSheaf_eq (T : Scheme.{u})
    [HasWeakSheafify T.smallEtaleTopology (ModuleCat (ZMod ℓ))] :
    constantZModSheaf T =
      (constantSheaf T.smallEtaleTopology (ModuleCat (ZMod ℓ))).obj
        (.of (ZMod ℓ) (ZMod ℓ)) := rfl

/-- Inverse image of an étale `F_ℓ`-sheaf along a morphism of schemes. -/
abbrev smallEtaleModuleSheafPullback {S T : Scheme.{u}} (f : T ⟶ S)
    [HasWeakSheafify T.smallEtaleTopology (ModuleCat (ZMod ℓ))]
    [∀ P : S.Etaleᵒᵖ ⥤ ModuleCat (ZMod ℓ),
      (smallEtalePullback f).op.HasLeftKanExtension P]
    (F : Sheaf S.smallEtaleTopology (ModuleCat (ZMod ℓ))) :
    Sheaf T.smallEtaleTopology (ModuleCat (ZMod ℓ)) :=
  ((smallEtalePullback f).sheafPullback (ModuleCat (ZMod ℓ))
    S.smallEtaleTopology T.smallEtaleTopology).obj F

/-- Étale inverse image is sheaf pullback along base change on the small étale sites. -/
theorem smallEtaleModuleSheafPullback_eq {S T : Scheme.{u}} (f : T ⟶ S)
    [HasWeakSheafify T.smallEtaleTopology (ModuleCat (ZMod ℓ))]
    [∀ P : S.Etaleᵒᵖ ⥤ ModuleCat (ZMod ℓ),
      (smallEtalePullback f).op.HasLeftKanExtension P]
    (F : Sheaf S.smallEtaleTopology (ModuleCat (ZMod ℓ))) :
    smallEtaleModuleSheafPullback f F =
      ((smallEtalePullback f).sheafPullback (ModuleCat (ZMod ℓ))
        S.smallEtaleTopology T.smallEtaleTopology).obj F := rfl

variable {T : Scheme.{u}}
variable {F : Sheaf T.smallEtaleTopology (ModuleCat (ZMod ℓ))}
variable [HasWeakSheafify T.smallEtaleTopology (ModuleCat (ZMod ℓ))]

/-- Adjacent filtration stages of an étale `F_ℓ`-sheaf whose cokernel is `constantZModSheaf T`. -/
def hasConstantZModSuccessiveQuotient (G H : Subobject F) : Prop :=
  ∃ hle : G ≤ H,
    Nonempty (cokernel (Subobject.ofLE G H hle) ≅ constantZModSheaf T)

/-- A successive quotient is constant of value `ZMod ℓ` exactly when the larger subobject
dominates the smaller one and the cokernel of the inclusion is that constant sheaf. -/
theorem hasConstantZModSuccessiveQuotient_iff (G H : Subobject F) :
    hasConstantZModSuccessiveQuotient G H ↔
      ∃ hle : G ≤ H,
        Nonempty (cokernel (Subobject.ofLE G H hle) ≅ constantZModSheaf T) := Iff.rfl

end ZMod

section CommModule

/-- Inverse image of an étale sheaf of `Λ`-modules along a morphism of schemes. -/
abbrev smallEtaleCommModuleSheafPullback {S T : Scheme.{u}} (f : T ⟶ S)
    {Λ : Type (u + 1)} [CommRing Λ]
    [HasWeakSheafify T.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
    [∀ P : S.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} Λ,
      (smallEtalePullback f).op.HasLeftKanExtension P]
    (F : Sheaf S.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ) :=
  ((smallEtalePullback f).sheafPullback (ModuleCat.{u + 1} Λ)
    S.smallEtaleTopology T.smallEtaleTopology).obj F

/-- Étale inverse image of a sheaf of modules is sheaf pullback along base change
on the small étale sites. -/
theorem smallEtaleCommModuleSheafPullback_eq {S T : Scheme.{u}} (f : T ⟶ S)
    {Λ : Type (u + 1)} [CommRing Λ]
    [HasWeakSheafify T.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
    [∀ P : S.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} Λ,
      (smallEtalePullback f).op.HasLeftKanExtension P]
    (F : Sheaf S.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    smallEtaleCommModuleSheafPullback f F =
      ((smallEtalePullback f).sheafPullback (ModuleCat.{u + 1} Λ)
        S.smallEtaleTopology T.smallEtaleTopology).obj F :=
  rfl

variable {T : Scheme.{u}} {Λ : Type (u + 1)} [CommRing Λ]
variable {F : Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ)}
variable [HasWeakSheafify T.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
variable [HasCokernels (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ))]
variable [HasZeroObject (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ))]

/-- Adjacent filtration stages of an étale sheaf of `Λ`-modules whose cokernel is a
constant sheaf of a finite `Λ`-module. -/
def hasConstantFiniteModuleSuccessiveQuotient (G H : Subobject F) : Prop :=
  ∃ hle : G ≤ H,
    ∃ M : ModuleCat.{u + 1} Λ, Module.Finite Λ M ∧
      Nonempty
        (cokernel (Subobject.ofLE G H hle) ≅
          (constantSheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ)).obj M)

/-- A successive quotient is constant of finite type exactly when the larger subobject
dominates the smaller one and the cokernel of the inclusion is the constant sheaf of
some finite `Λ`-module. -/
theorem hasConstantFiniteModuleSuccessiveQuotient_iff (G H : Subobject F) :
    hasConstantFiniteModuleSuccessiveQuotient G H ↔
      ∃ hle : G ≤ H,
        ∃ M : ModuleCat.{u + 1} Λ, Module.Finite Λ M ∧
          Nonempty
            (cokernel (Subobject.ofLE G H hle) ≅
              (constantSheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ)).obj M) :=
  Iff.rfl

end CommModule

end AlgebraicGeometry.Scheme
