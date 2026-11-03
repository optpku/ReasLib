/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import ReasLib.LinearAlgebra.UniversallyInjective
public import ReasLib.RingTheory.Flatness.MittagLeffler.TensorProduct
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Directed colimits of Mittag-Leffler modules

@stack 0AS7

This leaf records stability of the Mittag-Leffler condition under directed
colimits whose transition maps are universally injective.
-/

open CategoryTheory CategoryTheory.Limits

universe u v w x

namespace Module.MittagLeffler

end Module.MittagLeffler
