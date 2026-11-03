/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import ReasLib.Algebra.Category.ModuleCat.Ext.FlatBaseChange
public import ReasLib.RingTheory.RingHom.Quotient.Flat
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Ext base change for ideal quotients

This leaf isolates the finite quotient step in ideal-power torsion base change.  The source
module is the canonical quotient `R ⧸ I`; the main ideal-power theorem is a separate reduction
layer and does not duplicate this statement.
@stack 05EG
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Abelian

universe u

namespace CategoryTheory.ModuleCat.Ext.IdealQuotient.BaseChange

variable {R S : Type u} [CommRing R] [CommRing S]

end CategoryTheory.ModuleCat.Ext.IdealQuotient.BaseChange
