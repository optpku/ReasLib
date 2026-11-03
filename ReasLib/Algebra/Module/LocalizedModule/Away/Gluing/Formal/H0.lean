/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.LocalizedModule.Away.BaseChange
public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.BaseChange
public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.Formal
public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.OfModule
import Mathlib.Tactic.CrossRefAttribute

/-!
# Degree-Zero Sections of Formal Gluing Data

The degree-zero module of a formal gluing object is the kernel of the
difference between its global-to-local maps and its glued-source-to-local
maps.  The target local modules are restricted along the source path through
`Localization.awayMap`; the canonical restriction-of-scalars square compares
that path with the target-ring path used by the global module.

@stack 05EL
-/

@[expose] public section

open CategoryTheory
open scoped ModuleCat.Algebra

universe u v w

noncomputable section

namespace LocalizedModule.Away.FormalGluing

variable {R S : Type u} [CommRing R] [CommRing S]
variable {ι : Type w} {φ : R →+* S} {f : ι → R}

end LocalizedModule.Away.FormalGluing
