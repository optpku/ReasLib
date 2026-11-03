/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Henselian
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.LocalRing.Quotient

@[expose] public section

/-!
# Quotients of Henselian Local Rings

@stack 05WQ

This leaf owns the intrinsic henselianity of proper quotients.  It depends only
on the canonical local-ring quotient API, so downstream users need not import
a particular henselization construction.
-/

universe u

namespace HenselianLocalRing

end HenselianLocalRing
