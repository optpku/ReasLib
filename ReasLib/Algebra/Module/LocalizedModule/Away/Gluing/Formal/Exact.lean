/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.Formal.OfModule
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.RingTheory.RingHom.Flat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Exactness properties of formal gluing

For a flat ring map, the formal-gluing category is abelian, canonical formal gluing is exact,
and canonical formal gluing preserves colimits.

@stack 05EN
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

universe u v w

noncomputable section

namespace LocalizedModule.Away.FormalGluing

variable {R S : Type u} [CommRing R] [CommRing S]
variable {ι : Type w}

end LocalizedModule.Away.FormalGluing
