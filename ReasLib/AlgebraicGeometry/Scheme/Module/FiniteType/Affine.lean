/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
public import ReasLib.AlgebraicGeometry.RingedSite.Module.ChangeOfRings
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpensRingedSite.Basic
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Affine
import all ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Affine
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.LocalGeneration
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pullback

/-!
# Finite-type modules on affine opens

This module relates finite type of a quasicoherent module sheaf to finite generation of its
sections on affine open subschemes.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- On an affine open, the global sections of a module sheaf agree with the global sections
of its restriction to the associated affine scheme. -/
noncomputable def affineOpenSectionsIso {X : Scheme.{u}} (M : X.Modules)
    (U : X.affineOpens) :
    (moduleSpecΓFunctor (R := Γ(X, U))).obj
        ((@restrictFunctor _ _ U.2.fromSpec
          (IsAffineOpen.isOpenImmersion_fromSpec U.2)).obj M) ≅
      ModuleCat.of Γ(X, U) Γ(M, U.1) := by
  let g := U.2.fromSpec
  letI : IsOpenImmersion g := IsAffineOpen.isOpenImmersion_fromSpec U.2
  let hImage : g ''ᵁ (⊤ : (Spec Γ(X, U)).Opens) = U.1 :=
    g.image_top_eq_opensRange.trans U.2.opensRange_fromSpec
  let eAdd :
      (forget₂ (ModuleCat Γ(X, U)) AddCommGrpCat).obj
          ((moduleSpecΓFunctor (R := Γ(X, U))).obj
            ((restrictFunctor g).obj M)) ≅
        (forget₂ (ModuleCat Γ(X, U)) AddCommGrpCat).obj
          (ModuleCat.of Γ(X, U) Γ(M, U.1)) :=
    M.restrictAppIso g ⊤ ≪≫
      M.presheaf.mapIso (eqToIso hImage).symm.op
  exact ModuleCat.isoMk eAdd (by
    intro r
    ext x
    let N := (restrictFunctor g).obj M
    let xN : Γ(N, (⊤ : (Spec Γ(X, U)).Opens)) := x
    change r • (M.presheaf.map (eqToHom hImage.symm).op
      ((M.restrictAppIso g ⊤).hom xN)) =
      M.presheaf.map (eqToHom hImage.symm).op
        ((M.restrictAppIso g ⊤).hom
          (((Scheme.ΓSpecIso Γ(X, U)).inv.hom r) • xN))
    rw [smul_restrictAppIso_hom_apply]
    rw [M.map_smul]
    have hRing := congrArg Iso.hom (fromSpecGammaIsoTop U)
    have hr := congrArg
      (fun f => f.hom ((Scheme.ΓSpecIso Γ(X, U)).inv.hom r)) hRing
    simp only [Iso.trans_hom, CommRingCat.hom_comp, Iso.inv_hom_id_apply] at hr
    exact congrArg
      (fun s : Γ(X, U) => s •
        (M.presheaf.map (eqToHom hImage.symm).op
          ((M.restrictAppIso g ⊤).hom xN))) hr.symm)

end AlgebraicGeometry.Scheme.Modules
