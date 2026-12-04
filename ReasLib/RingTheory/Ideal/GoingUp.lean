/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-!
# Going up for integral extensions

This module re-exports Mathlib's going-up results for integral extensions,
which lift an inclusion of prime ideals from a chosen prime over the smaller
ideal. It also re-exports finiteness conditions for modules and ring maps,
basic results on integral closure, and the maximal ideal of a local ring.
-/

@[expose] public section

universe u v

namespace RingHom

end RingHom
