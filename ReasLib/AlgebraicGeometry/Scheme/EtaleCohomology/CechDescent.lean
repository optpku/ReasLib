/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Sites.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.AbelianPullback
public import ReasLib.AlgebraicTopology.Cech.Nerve.LowDegree
public import ReasLib.CategoryTheory.Homology.SpectralSequence.FiniteAbutment
public import ReasLib.CategoryTheory.Sites.Derived.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Acyclicity

/-!
# Čech descent data for abelian étale sheaves

For a scheme morphism `f : X ⟶ Y` with Čech nerve `X_•`, this module
records the structure maps `fₙ : Xₙ ⟶ Y`, the sheaves `fₙ* fₙ⁻¹ F`,
and the adjunction units that give the augmentation and terms of the
augmented Čech complex. It also names the cohomology groups
`H^q_étale(Xₚ, fₚ⁻¹ F)` and `H^n_étale(Y, F)` that serve as the first-page
and abutment targets for Čech descent.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicTopology
open scoped Simplicial

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [(Arrow.mk f).HasCechNerve]

/-- The Čech nerve of a scheme morphism, as a simplicial scheme. -/
abbrev finiteCechNerve : SimplicialObject Scheme.{u} :=
  (Arrow.mk f).cechNerve

/-- The degree-`n` scheme `X_n` in the Čech nerve of `f`, the `(n + 1)`-fold fibre product of
`X` over `Y`. -/
abbrev finiteCechScheme (n : ℕ) : Scheme.{u} :=
  (finiteCechNerve f).obj (op ⦋n⦌)

/-- The structure map `f_n : X_n ⟶ Y` of a Čech-nerve degree. -/
abbrev finiteCechMap (n : ℕ) : finiteCechScheme f n ⟶ Y :=
  Arrow.cechNerve.base (Arrow.mk f) (op ⦋n⦌)

/-- A simplex operator acts on Čech-nerve schemes by the simplicial structure maps. -/
abbrev finiteCechNerve_map {n m : SimplexCategory} (α : n ⟶ m) :
    finiteCechScheme f m.len ⟶ finiteCechScheme f n.len :=
  (finiteCechNerve f).map α.op

/-- The inverse image `f_n⁻¹ F` of an abelian étale sheaf along a Čech-nerve projection. -/
abbrev finiteCechInverseImage (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) :
    Sheaf (finiteCechScheme f n).smallEtaleTopology AddCommGrpCat.{u} :=
  (abelianInverseImage (finiteCechMap f n)).obj F

/-- The sheaf `F_n = f_{n,*} f_n⁻¹ F` on `Y.smallEtaleTopology`. -/
abbrev finiteCechSheaf (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) :
    Sheaf Y.smallEtaleTopology AddCommGrpCat.{u} :=
  ((smallEtalePullback (finiteCechMap f n)).sheafPushforwardContinuous AddCommGrpCat.{u}
    Y.smallEtaleTopology (finiteCechScheme f n).smallEtaleTopology).obj
      (finiteCechInverseImage f F n)

/-- The adjunction unit `F ⟶ f_{n,*} f_n⁻¹ F`. -/
abbrev finiteCech_unit (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) :
    F ⟶ finiteCechSheaf f F n :=
  (abelianAdjunctionDirectImage (finiteCechMap f n)).unit.app F

/-- The canonical augmentation `F ⟶ F_0`. -/
abbrev finiteCech_augmentation (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) :
    F ⟶ finiteCechSheaf f F 0 :=
  finiteCech_unit f F 0

/-- The sequential inverse image along a Čech-nerve operator. -/
abbrev finiteCechInverseImage_comp (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})
    {n m : SimplexCategory} (α : n ⟶ m) :
    Sheaf (finiteCechScheme f m.len).smallEtaleTopology AddCommGrpCat.{u} :=
  (abelianInverseImage (finiteCechNerve_map f α)).obj
    (finiteCechInverseImage f F n.len)

variable [Abelian (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})]

/-- The objects of the augmented alternating Čech complex: `F` in degree `0` and `F_{n-1}` afterwards. -/
abbrev finiteCechComplex_X (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) :
    ℕ → Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}
  | 0 => F
  | n + 1 => finiteCechSheaf f F n

/-- The first-page target `H^q_étale(X_p, f_p⁻¹ F)`. -/
abbrev finiteCech_pageOne (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})
    [∀ n : ℕ, HasSheafify (finiteCechScheme f n).smallEtaleTopology AddCommGrpCat.{u}]
    [∀ n : ℕ, Abelian (Sheaf (finiteCechScheme f n).smallEtaleTopology AddCommGrpCat.{u})]
    [∀ n : ℕ,
      HasInjectiveResolutions (Sheaf (finiteCechScheme f n).smallEtaleTopology AddCommGrpCat.{u})]
    [∀ n : ℕ, HasTerminal (finiteCechScheme f n).Etale]
    [∀ n : ℕ,
      (siteAbelianSectionsFunctor (finiteCechScheme f n).smallEtaleTopology
        (terminal (finiteCechScheme f n).Etale)).Additive]
    (p q : ℕ) :
    AddCommGrpCat.{u} :=
  ((siteAbelianSectionsFunctor (finiteCechScheme f p).smallEtaleTopology
    (terminal (finiteCechScheme f p).Etale)).rightDerived q).obj
      (finiteCechInverseImage f F p)

/-- The abutment target `H^n_étale(Y, F)`. -/
abbrev finiteCech_abutment (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
    [HasInjectiveResolutions (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})]
    [HasTerminal Y.Etale]
    [(siteAbelianSectionsFunctor Y.smallEtaleTopology (terminal Y.Etale)).Additive]
    (n : ℕ) :
    AddCommGrpCat.{u} :=
  ((siteAbelianSectionsFunctor Y.smallEtaleTopology (terminal Y.Etale)).rightDerived n).obj F

end AlgebraicGeometry.Scheme.Etale
