/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Smooth.Basic

/-!
# Lifting for formally smooth algebras

This module re-exports `Mathlib.RingTheory.Smooth.Basic`, which provides formal
smoothness and smoothness for commutative algebras. An algebra is formally smooth
exactly when its algebra maps into quotients by square-zero ideals always lift
through the quotient map. The lifting property extends to nilpotent ideals, and
smoothness adds the condition of finite presentation.
-/

@[expose] public section

universe u v

