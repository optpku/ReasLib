/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Depth
public import Mathlib.Algebra.Regular.Defs

/-!
# Imports for depth and regular elements

This module re-exports depth with respect to an ideal, measured by lengths of
regular sequences in that ideal, and its specialization to the maximal ideal
in a local ring. It also exports the definitions of regular elements, which
supply the injectivity conditions for multiplication used in regularity
arguments.
-/

@[expose] public section

open scoped ENat

universe u

