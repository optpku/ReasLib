/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Projective-dimension bounds in short exact sequences

This leaf exposes the successor-shifted `HasProjectiveDimensionLE` view of Mathlib's canonical
`HasProjectiveDimensionLT` short-exact lemmas. The statements live at the natural level of an
arbitrary abelian category; module-category applications are specializations.
-/

@[expose] public section

universe v u

namespace CategoryTheory.ShortComplex.ShortExact

variable {C : Type u} [Category.{v} C] [Abelian C] {S : ShortComplex C}

end CategoryTheory.ShortComplex.ShortExact
