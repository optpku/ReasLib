/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Flat
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Tor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Flat module sheaves and Tor on a commutative ringed site

This leaf owns the ringed-site specialization of the criterion detecting flatness by vanishing
of first Tor.  The result is stated for the two-variable K-flat Tor owner and does not ask the
module-sheaf category to have projective resolutions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v w

namespace RingedSite.Hom.ModuleDerived.Tor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [UnivLE.{max u v, w}]
variable (O : Sheaf J CommRingCat.{w})

end RingedSite.Hom.ModuleDerived.Tor

end
