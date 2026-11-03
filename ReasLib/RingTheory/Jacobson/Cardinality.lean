/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.MvPolynomial
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.TensorProduct.Basic
public import ReasLib.RingTheory.LocalRing.ResidueField.MaximalIdeal
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Cardinality criteria for Jacobson rings

This file records the residue-field algebraicity and Jacobson-ring consequences of the standard
cardinality argument, both for generated algebras and for scalar extensions.
-/

open Cardinal
open scoped TensorProduct

universe u v w

namespace Algebra.IsAlgebraic

end Algebra.IsAlgebraic

namespace IsJacobsonRing

end IsJacobsonRing
