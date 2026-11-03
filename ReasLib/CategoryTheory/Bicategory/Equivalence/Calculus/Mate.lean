/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Equivalence.Calculus.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Invertible mates along bicategorical equivalences

This leaf owns the invertible mate of an invertible square transported across
two bicategorical equivalences.
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open Bicategory
open scoped Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

namespace Bicategory.Equivalence

variable {a b c d : B} {g : a ⟶ c} {h : b ⟶ d}

end Bicategory.Equivalence

end CategoryTheory
