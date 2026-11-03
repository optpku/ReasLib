/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.Formal
public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.OfModule.BaseChange
import Mathlib.Tactic.CrossRefAttribute

/-!
# The Canonical Formal-Gluing Functor

A source module determines a formal gluing object: extend it to the target
ring, localize it over the source principal-open family, and use the canonical
base-change comparison between the resulting target-side gluing data.

@stack 05EL
-/

@[expose] public section

open CategoryTheory

universe u v w

noncomputable section

namespace LocalizedModule.Away.FormalGluing

variable {R S : Type u} [CommRing R] [CommRing S]
variable {ι : Type w}

end LocalizedModule.Away.FormalGluing
