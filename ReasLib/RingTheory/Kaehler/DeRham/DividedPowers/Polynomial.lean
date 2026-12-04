/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Kaehler.DeRham.DividedPowers
public import ReasLib.RingTheory.DividedPowers.Polynomial
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Divided power polynomials and differential forms

This module re-exports divided power polynomial algebras, their formal divided powers,
and their universal property. It also re-exports the construction of relative divided
power differentials as a quotient of Kähler differentials, their exterior powers,
and the basic tensor product API for modules.
-/

@[expose] public section

open scoped TensorProduct

universe u v

namespace KaehlerDifferential.DeRham

end KaehlerDifferential.DeRham
