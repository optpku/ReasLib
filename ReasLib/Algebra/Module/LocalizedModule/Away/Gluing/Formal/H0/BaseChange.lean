/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.Formal.BaseChange
public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.Formal.H0.Adjunction
public import ReasLib.CategoryTheory.Adjunction.BaseChange
import Mathlib.Tactic.CrossRefAttribute

/-!
# Degree-zero formal-gluing base change

The right mate of the canonical `Can` base-change isomorphism is the
base-change map on degree-zero formal-gluing sections.  Invertibility is a
separate property of the ring square and is not built into this general map.

@stack 05EQ
-/

@[expose] public section

open CategoryTheory

universe u w

noncomputable section

namespace LocalizedModule.Away.FormalGluing

variable {R S Rp Sp : Type u}
variable [CommRing R] [CommRing S] [CommRing Rp] [CommRing Sp]
variable {ι : Type w} {f : ι → R}

end LocalizedModule.Away.FormalGluing
