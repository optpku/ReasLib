/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommAlgCat.Over.Target.Localization
public import ReasLib.Algebra.Category.CommAlgCat.Over.Etale
public import ReasLib.RingTheory.RingHom.IndEtale.Basic
public import ReasLib.RingTheory.Etale.Essential
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

open CategoryTheory

/-!
# Localized pointed etale algebras

The target-kernel localization maps, their relative algebra structures, and
their ring-level functoriality are owned by `CommAlgCat.Over.Target.Localization`.
This leaf adds precisely the facts that use the etaleness of an object
(essential etaleness and ind-etaleness of the localized map) and the resulting
categorical diagram.

@stack 04GV
-/

universe u v

namespace CommAlgCat.Over.Etale

namespace Localization

variable {R : Type u} {T : Type v} [CommRing R] [CommRing T] [IsDomain T] [Algebra R T]
variable {p : Ideal R} [p.IsPrime]

/-! ### Etale restriction -/

end Localization

end CommAlgCat.Over.Etale
