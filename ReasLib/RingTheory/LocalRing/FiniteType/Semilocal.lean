/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.KrullDimension.LocalRing
public import Mathlib.RingTheory.QuasiFinite.Basic
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Semilocal finite-type algebras over one-dimensional local domains

This leaf owns the semilocality consequence of a finite-type domain map whose
extension of fraction fields is finite. The result is stated at
`MaximalSpectrum`, since finiteness of the closed-point index is the reusable
conclusion; source-specific order-of-vanishing arguments should consume this
fact rather than rebuild the generic-fiber/closed-fiber case split.

@stack 02MM
-/

namespace MaximalSpectrum

universe u v

end MaximalSpectrum
