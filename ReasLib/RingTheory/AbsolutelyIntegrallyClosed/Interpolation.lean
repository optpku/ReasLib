/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import ReasLib.RingTheory.AbsolutelyIntegrallyClosed
public import ReasLib.RingTheory.AdjoinRoot.Unit

/-!
# Ring constructions for interpolation

This module reexports the theory of absolutely integrally closed rings, in
which every monic polynomial splits, together with the adjoined-root interface.
It also reexports cyclotomic polynomials, localization at the powers of an
element, and operations on quotients by ideals.
-/

@[expose] public section

open Polynomial

universe u v

namespace IsAbsolutelyIntegrallyClosed

noncomputable section

end

end IsAbsolutelyIntegrallyClosed

end
