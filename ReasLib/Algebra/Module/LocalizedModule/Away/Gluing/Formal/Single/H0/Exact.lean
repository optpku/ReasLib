/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.BeauvilleLaszlo
public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.Formal.Single.H0
import Mathlib.Tactic.CrossRefAttribute

/-!
# Exact degree-zero sequences for single-principal-open formal gluing

For a Beauville--Laszlo glueing pair, the three canonical degree-zero
sequences attached to a single-principal-open pullback datum are short exact.
Their concrete maps and `ShortComplex` data are owned by
`LocalizedModule.Away.FormalGluing.Single.H0`; this leaf contains only the
exactness bridges.

@stack 0BP3
@stack 0BP4
@stack 0BP5
-/

@[expose] public section

open LocalizedModule.Away.FormalGluing

universe u

noncomputable section

namespace LocalizedModule.Away.FormalGluing.Single

variable {R S : Type u} [CommRing R] [CommRing S]

namespace BaseChange

variable [Algebra R S]

end BaseChange

end LocalizedModule.Away.FormalGluing.Single
