/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Ext.FlatBaseChange.Coproduct
public import ReasLib.Algebra.Category.ModuleCat.Ext.FlatBaseChange.Epi
public import ReasLib.Algebra.Category.ModuleCat.Ext.IdealQuotient.BaseChange
public import ReasLib.Algebra.Category.ModuleCat.IdealPower.BaseChange
public import ReasLib.Algebra.Module.IdealPower.Cover

/-!
# Ext Base Change for Ideal-Power Torsion Modules

@stack 05EG

For a flat ring map inducing an isomorphism modulo a finitely generated ideal,
the direct base-change map on Ext is an isomorphism when the source is supported
on powers of that ideal.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian

universe u

namespace CategoryTheory.ModuleCat.Ext.IdealPower.BaseChange

variable {R S : Type u} [CommRing R] [CommRing S]

end CategoryTheory.ModuleCat.Ext.IdealPower.BaseChange
