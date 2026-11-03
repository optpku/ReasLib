/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Flat.Basic
public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.Formal.OfModule
public import ReasLib.RingTheory.Finiteness.Projective
import Mathlib.Tactic.CrossRefAttribute

/-!
# Module properties under formal gluing

Finite generation, finite presentation, flatness, and projectivity can be
tested on the base-change component and the principal-localization components
of a finite formal-gluing cover.

@stack 05EU
-/

@[expose] public section

open scoped TensorProduct

universe u v

namespace LocalizedModule.Away.FormalGluing

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
variable {t : ℕ} (f : Fin t → R)
variable {M : Type v} [AddCommGroup M] [Module R M]

end LocalizedModule.Away.FormalGluing
