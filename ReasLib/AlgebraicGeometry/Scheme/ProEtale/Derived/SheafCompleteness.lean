/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ProEtale.Derived.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.IdealPower

/-!
# Ideal-power quotients and completeness on the pro-étale site

This module brings the constant coefficient ring and its ideal sheaves on the small
pro-étale site together with the sheafified quotients by ideal powers. It reexports the
inverse system of these quotients and the canonical comparison map from a sheaf to its
inverse limit.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Sheaf
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.ProetaleDerived
  (constantCoefficientRing  constantCoefficientIdeal)
open RingedSite.Hom.ModuleDerived

noncomputable section

universe u w

namespace AlgebraicGeometry.Scheme.ProEt
namespace DerivedComplete

variable {X : Scheme.{u}} {Λ : Type w} [CommRing Λ]
variable [HasWeakSheafify (ProEt.topology X) (ModuleCat.{w} Λ)]
variable [HasWeakSheafify (ProEt.topology X) CommRingCat.{w}]
variable [HasWeakSheafify (ProEt.topology X) RingCat.{w}]
variable [HasWeakSheafify (ProEt.topology X) AddCommGrpCat.{w}]
variable [(ProEt.topology X).WEqualsLocallyBijective RingCat.{w}]
variable [(ProEt.topology X).WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [(ProEt.topology X).HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [(ProEt.topology X).HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
variable [(ProEt.topology X).PreservesSheafification (forget₂ CommRingCat.{w} RingCat.{w})]
variable [UnivLE.{u + 1, w}]

end DerivedComplete
end AlgebraicGeometry.Scheme.ProEt
