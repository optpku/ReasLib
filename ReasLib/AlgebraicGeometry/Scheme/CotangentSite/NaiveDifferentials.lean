/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Differentials
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SameSiteTensorExtension
public import ReasLib.AlgebraicGeometry.Scheme.CotangentSite.Sheafification
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.Algebra.Category.CommRingCat.Colimits
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.PullbackSections
public import ReasLib.AlgebraicGeometry.RingedSite.Module.ChangeOfRings
public import ReasLib.AlgebraicGeometry.Scheme.OverSpec

/-!
# Differentials of polynomial affine diagrams

Raw Kähler and tensor presheaves retain their sectionwise formulas in the
original coefficient universe. Differential sheaves use the associated ring
sheaves in the successor universe, and tensor pullback is sheaf-level extension
of scalars. Sheafification comparisons are global, rather than equalities of
raw values at individual diagrams.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry
open PresheafOfModules.DifferentialsConstruction
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CotangentSite

variable (Λ : CommRingCat.{u}) (X : Scheme.{u}) [X.Over (Spec Λ)]

/-- The base-ring map to global functions on the actual affine target. -/
def structureMap (P : category Λ X) : Λ ⟶ Γ(P.right.obj.left, ⊤) :=
  homToSpecGlobalSectionsEquiv P.right.obj.left Λ P.right.obj.hom

/-- The raw constant-to-functions component at an affine diagram. -/
def constToStructurePresheafApp (P : (category Λ X)ᵒᵖ) :
    ((Functor.const (category Λ X)ᵒᵖ).obj Λ).obj P ⟶
      (structurePresheafComm Λ X).obj P :=
  structureMap Λ X P.unop

/-- The raw module of Kähler differentials of the target algebra. -/
def omegaSheafObj (P : category Λ X) : ModuleCat.{u} Γ(P.right.obj.left, ⊤) :=
  CommRingCat.KaehlerDifferential (structureMap Λ X P)

/-- Raw pullback differentials are extension of scalars from target functions
to open-vertex functions. -/
def omegaPullbackObj (P : category Λ X) : ModuleCat.{u} Γ(P.left.left, ⊤) :=
  (ModuleCat.extendScalars P.hom.left.appTop.hom).obj (omegaSheafObj Λ X P)

end AlgebraicGeometry.Scheme.CotangentSite
