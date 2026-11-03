/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Quotient
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.ChangeOfRings
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.TorDimension
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Tensor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Tor-amplitude over ideal-power quotients

The quotient ringed sites, their projections, and the associated derived extensions of scalars
are reusable data indexed by every natural exponent.  The propagation results only require a
positive exponent, reflecting the mathematical statement rather than restricting the data owner.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open RingedSite.Hom

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite.IdealSheaf.PowerQuotient

-- Use the existing standard derived model and the native tensor totalizations.

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [UnivLE.{max u v, w}]
variable [HasWeakSheafify J CommRingCat.{w}]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {O : Sheaf J CommRingCat.{w}}

end SheafOfModules.RingedSite.IdealSheaf.PowerQuotient
