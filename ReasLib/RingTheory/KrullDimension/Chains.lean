/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.KrullDimension.Basic

/-!
# Krull dimension and chains of prime ideals

This module re-exports ring Krull dimension and bounds on it. Krull dimension is
computed from the lengths of chains in the prime spectrum ordered by strict
inclusion of prime ideals.
-/

@[expose] public section

universe u

