/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.CategoryTheory.Sites.PreservesSheafification
public import Mathlib.CategoryTheory.Sites.Whiskering
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteSupport.Admissible

/-!
# Compact-support direct image for étale sheaves of modules

The functor `f_!` on sheaves of `Λ`-modules, obtained by sheafifying the
colimit of supported module sections `H_Z(F)` over admissible locally closed
subsets of `|X_V|`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
open TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyQuasiFinite f]
variable (Λ : Type u) [Ring Λ]
variable [X.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
variable [Y.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]

/-- The underlying abelian étale sheaf of a sheaf of `Λ`-modules. -/
def etaleModuleForget {S : Scheme.{u}}
    [S.smallEtaleTopology.HasSheafCompose
      (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
    (F : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) :
    Sheaf S.smallEtaleTopology AddCommGrpCat.{u} :=
  (sheafCompose S.smallEtaleTopology
    (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})).obj F

/-- The image of a module section in the underlying abelian étale sheaf. -/
def forgetModuleSection {S : Scheme.{u}}
    [S.smallEtaleTopology.HasSheafCompose
      (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
    (F : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) {U : S.Etale}
    (σ : F.1.obj (op U)) : (etaleModuleForget Λ F).1.obj (op U) :=
  ((forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).map (𝟙 (F.1.obj (op U)))).hom σ

namespace FiniteSupport

end FiniteSupport

variable [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]

variable [Y.smallEtaleTopology.PreservesSheafification
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]

end AlgebraicGeometry.Scheme.Etale

end
