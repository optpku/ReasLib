/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.EssentialImage
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.BaseChange
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Affine
import Mathlib.Tactic.CrossRefAttribute

/-!
# Quasi-coherent modules on the affine étale site of an algebraic space

This module packages the commutative structure presheaf, affine restriction, and
quasi-coherent comparison functors used to relate module presheaves on
`X_affine,étale` with quasi-coherent modules on an algebraic space `X`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Presheaf Opposite AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.AffineEtale

/-- The commutative global-sections presheaf on the affine étale site of an algebraic
space. -/
abbrev commStructurePresheaf {S : Scheme.{u}} (X : AlgebraicSpace S) :
    (affineEtaleSite X)ᵒᵖ ⥤ CommRingCat.{u} :=
  (affineEtaleToScheme X).op ⋙ Scheme.Γ

namespace restriction

end restriction

namespace qcRestriction

end qcRestriction

/-- Objectwise base-change compatibility for a module presheaf on the affine
étale site: each adjoint transpose `F(U') ⊗_{𝒪_X(U')} 𝒪_X(U) ⟶ F(U)` is an
isomorphism. -/
abbrev baseChangeCompatible {S : Scheme.{u}} {X : AlgebraicSpace S}
    (F : PresheafOfModules.{u} (ringPresheafOfComm (commStructurePresheaf X))) : Prop :=
  PresheafOfModules.BaseChange.compatible (commStructurePresheaf X) F

end AlgebraicGeometry.AlgebraicSpace.AffineEtale
