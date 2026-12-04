/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.End.FiniteLength.Pi
public import ReasLib.Algebra.Module.End.FiniteLength.BaseChange
public import ReasLib.Algebra.Module.End.FiniteLength.Norm
public import Mathlib.Algebra.Ring.NonZeroDivisors


/-!
# Imports for finite-length determinants and norms

This module gathers the finite-length endomorphism imports for products,
flat local base change, and residue-field norms. It also re-exports
Mathlib's non-zero-divisor API.
-/

@[expose] public section

noncomputable section

open IsLocalRing
open scoped BigOperators TensorProduct

universe u v w x y

namespace Algebra

end Algebra

end
