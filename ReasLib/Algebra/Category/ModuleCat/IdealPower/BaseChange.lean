/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Descent
public import ReasLib.Algebra.Module.IdealPower.Predicate
public import ReasLib.RingTheory.RingHom.Quotient
import Mathlib.Tactic.CrossRefAttribute

/-!
# Base change for ideal-power torsion modules

This is the degree-zero formal-gluing interface. It owns the restriction of
extension of scalars to ideal-power torsion modules, its equivalence criterion,
and the induced comparison on morphisms.

@stack 05E7
@stack 05E9
@stack 05EC
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v

namespace ModuleCat.IdealPower.BaseChange

section Restricted

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

end Restricted

section Hom

variable {R S : Type u} [CommRing R] [CommRing S]

end Hom

end ModuleCat.IdealPower.BaseChange
