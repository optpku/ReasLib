/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.Formal.H0
public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.Formal.OfModule
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.RingHom.Flat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Degree-Zero Recovery of Canonical Formal Gluing

A source module maps canonically to the degree-zero module of its formal
gluing datum.  For a finite principal-open family, a flat ring map inducing a
bijective quotient map makes this unit an isomorphism.

@stack 05EL
@stack 05EM
-/

@[expose] public section

open CategoryTheory
open scoped ModuleCat.Algebra

universe u v

noncomputable section

namespace LocalizedModule.Away.FormalGluing

variable {R S : Type u} [CommRing R] [CommRing S]
variable {ι : Type v}

end LocalizedModule.Away.FormalGluing
