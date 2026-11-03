/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.BeauvilleLaszlo.Finite
public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.BeauvilleLaszlo.Replacement
public import ReasLib.RingTheory.Finiteness.Projective.Flat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Module properties over a Beauville--Laszlo glueing pair

Flatness and finite projectivity are detected after extension to the target
ring and localization away from the distinguished element.  The ring map is
kept explicit; the target-ring tensor product is formed using its associated
algebra structure only inside the theorem statements.

@stack 0BP7
@stack 0BP6
-/

@[expose] public section

open scoped TensorProduct

universe u v

namespace LocalizedModule.Away.BeauvilleLaszlo

variable {R S : Type u} [CommRing R] [CommRing S]

end LocalizedModule.Away.BeauvilleLaszlo
