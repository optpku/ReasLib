/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.CategoryTheory.Sites.Limits
public import ReasLib.AlgebraicGeometry.Scheme.ProEtale.Derived.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Constant.AdicCompletion
public import ReasLib.CategoryTheory.Sites.LocallyConstant.Finite
public import ReasLib.CategoryTheory.Sites.WeaklyContractible

/-!
# Finite coproducts for pro-étale module sheaves

This module establishes existence of finite coproducts of sheaves of modules on the
small pro-étale site. The private existence proof uses colimits of modules and the
corresponding sheaf colimits. The module also reexports infrastructure for adic
completion, finite locally constant sheaves, and weakly contractible objects.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Sheaf
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.ProetaleDerived (constantCoefficientRing)

noncomputable section

universe u w

namespace AlgebraicGeometry.Scheme.ProEt

variable {X : Scheme.{u}} {Λ : Type w} [CommRing Λ]
variable [HasWeakSheafify (topology X) (ModuleCat.{w} Λ)]

-- Canonical shape evidence is bound locally to avoid repeated colimit-instance search.
-- This private proof must remain available in the exported coproduct type.
set_option backward.privateInPublic true in
private theorem finiteDiscreteSheafHasColimit (n : ℕ)
    (D : Discrete (Fin n) ⥤ Sheaf (topology X) (ModuleCat.{w} Λ)) :
    HasColimit D := by
  -- Local instance justification (search instability): Pin canonical additive-group colimits for this finite shape before constructing module colimits, avoiding the previously timing-out generic search.
  letI : HasColimitsOfShape (Discrete (Fin n)) AddCommGrpCat.{w} :=
    AddCommGrpCat.hasColimitsOfShape
  -- Local instance justification (search instability): Pin canonical module colimits for this finite shape before constructing sheaf colimits, avoiding the previously timing-out generic search.
  letI : HasColimitsOfShape (Discrete (Fin n)) (ModuleCat.{w} Λ) :=
    ModuleCat.hasColimitsOfShape (R := Λ) (J := Discrete (Fin n))
  have h : HasColimitsOfShape (Discrete (Fin n))
      (Sheaf (topology X) (ModuleCat.{w} Λ)) :=
    Sheaf.instHasColimitsOfShape
  exact h.has_colimit D

variable [HasWeakSheafify (topology X) CommRingCat.{w}]
variable [HasWeakSheafify (topology X) RingCat.{w}]
variable [HasWeakSheafify (topology X) AddCommGrpCat.{w}]
variable [(topology X).WEqualsLocallyBijective RingCat.{w}]
variable [(topology X).WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [(topology X).HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [(topology X).HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
variable [(topology X).PreservesSheafification (forget₂ CommRingCat.{w} RingCat.{w})]
variable [UnivLE.{u + 1, w}]
variable [LocallySmall
    (SheafOfModules (ringSheafOfComm (constantCoefficientRing X Λ)))]
variable [WellPowered
    (SheafOfModules (ringSheafOfComm (constantCoefficientRing X Λ)))]
variable [∀ U : X.ProEt, HasWeakSheafify ((topology X).over U) (ModuleCat.{w} Λ)]

-- The public type uses only the private proof of canonical colimit existence.

end AlgebraicGeometry.Scheme.ProEt
