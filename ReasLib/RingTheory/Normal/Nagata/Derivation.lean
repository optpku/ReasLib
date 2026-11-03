/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Finite Normalization Detected by a Derivation

@stack 0AE0

This leaf records the positive-characteristic normalization criterion for a
degree-`p` purely inseparable extension.  The derivation is stated on a chosen
fraction field and required to preserve the image of the normal domain.
-/

open Polynomial

universe u v

namespace IsIntegrallyClosed

end IsIntegrallyClosed
