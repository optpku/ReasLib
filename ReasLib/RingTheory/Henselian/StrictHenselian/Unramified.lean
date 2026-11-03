/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Henselian.Criteria
public import ReasLib.RingTheory.Henselian.Finite
public import ReasLib.RingTheory.Henselian.StrictHenselian
public import ReasLib.RingTheory.Unramified.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Unramified algebras over strictly henselian local rings

This leaf packages the finite-part decomposition of an unramified algebra over
a strictly henselian local ring.  It reuses the common finite-part and finite
product data owners.

@stack 04GL
-/

@[expose] public section

open IsLocalRing

universe u v

namespace StrictHenselianLocalRing.Unramified

end StrictHenselianLocalRing.Unramified
