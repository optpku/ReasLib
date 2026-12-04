/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import ReasLib.Algebra.Module.PureSpreadout
public import ReasLib.LinearAlgebra.TensorProduct.RightModule
public import ReasLib.LinearAlgebra.UniversallyInjective.Localization.Relative

/-!
# Imports for pure spreadout at a prime

This module collects the pure spreadout setup for finitely presented
modules and the theory of localization at a prime. It also re-exports
the scoped scalar action on a tensor product through its right factor
and the predicates for universal injectivity over a localized base ring.
-/

@[expose] public section

universe u v w

open scoped TensorProduct TensorProduct.Right

namespace Module.PureSpreadout

end Module.PureSpreadout
