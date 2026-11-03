/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.BaseChange
public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.OfModule
import Mathlib.Tactic.CrossRefAttribute

/-!
# Formal Gluing Across a Ring Map

A formal gluing object consists of a module over the target ring, gluing data
over a principal-open family in the source ring, and an isomorphism between
the two induced target-side gluing objects.

@stack 05EL
-/

@[expose] public section

open CategoryTheory

universe u v w

noncomputable section

namespace LocalizedModule.Away

variable {R S : Type u} [CommRing R] [CommRing S]
variable {ι : Type w}

namespace FormalGluing

variable {φ : R →+* S} {f : ι → R}

namespace Hom

end Hom

end FormalGluing

end LocalizedModule.Away
