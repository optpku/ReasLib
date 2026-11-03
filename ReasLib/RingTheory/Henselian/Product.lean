/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Henselian
import Mathlib.Tactic.CrossRefAttribute

/-!
# Products of henselian pairs

Henselianity of a product pair is equivalent to henselianity of every component pair.  The
component-to-product direction is a canonical instance; the reverse direction is an explicit
theorem to avoid a typeclass-search cycle between the product and its components.

@stack 0ATD
-/

@[expose] public section

universe u v

variable {J : Type v} {A : J → Type u} [∀ j, CommRing (A j)]
variable (I : ∀ j, Ideal (A j))

