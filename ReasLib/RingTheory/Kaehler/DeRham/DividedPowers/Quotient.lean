/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Kaehler.DeRham.DividedPowers
public import ReasLib.RingTheory.DividedPowers.Quotient
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Divided power differentials and quotients

This module re-exports relative divided power differentials, obtained by imposing
the divided power relations on Kähler differentials, and their exterior forms.
It also makes available the theory of sub-divided-power ideals, extension of
divided powers along quotient maps, and tensor products of modules.
-/

@[expose] public section

open scoped TensorProduct

universe u v

namespace KaehlerDifferential.DeRham

end KaehlerDifferential.DeRham
