/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
public import ReasLib.CategoryTheory.InverseSystem.Milnor.ShortExact.Universal
public import ReasLib.CategoryTheory.InverseSystem.ShortExact
import Mathlib.Tactic.CrossRefAttribute

/-!
# The Milnor Snake Sequence

This leaf supplies exactness of the product rows and packages the row diagram into the snake
lemma. Its connecting morphism and exact sequence are the canonical six-term Milnor API for a
short exact row of sequential inverse systems of abelian groups.
@stack 0H31
-/

@[expose] public section

open CategoryTheory.Limits Opposite

noncomputable section

universe v

namespace CategoryTheory.ShortComplex.ShortExact

open SequentialInverseSystem.Milnor SequentialInverseSystem.Milnor.ProductCone

end CategoryTheory.ShortComplex.ShortExact
