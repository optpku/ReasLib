/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.BaseChange
public import ReasLib.RingTheory.Localization.Away.Map
import Mathlib.Tactic.CrossRefAttribute

/-!
# Composition of base change for principal-open gluing

Base change of principal-open module gluing data is compatible with
composition of ring maps.  The local comparison is built from the canonical
localization/base-change isomorphisms and `ModuleCat.extendScalarsComp`;
only overlap compatibility and categorical coherence remain as proof units.

@stack 05EQ
-/

@[expose] public section

open CategoryTheory
open scoped ModuleCat.Algebra

universe u v w

noncomputable section

namespace LocalizedModule.Away.Gluing

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
variable {ι : Type w} {f : ι → R}

end LocalizedModule.Away.Gluing
