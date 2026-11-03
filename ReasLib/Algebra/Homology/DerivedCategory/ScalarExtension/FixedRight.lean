/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Tensor
public import ReasLib.Algebra.Homology.DerivedCategory.TensorProduct
import Mathlib.Tactic.CrossRefAttribute

/-!
# Fixed-right scalar-extension tensor comparison

@stack 064M

The scalar-extension tensor comparison is naturally a two-variable statement.  This leaf owns
the fixed-right specialization needed by change-of-rings towers, while retaining the canonical
two-variable comparison as the data owner.  The ring parameters are aligned here with the current
`ModuleCat` facade; the underlying scalar-extension and derived-tensor APIs remain universe-aware.
The specialization is a 064M projection formula; the three-ring 08YU composition is a separate
consumer and should not be conflated with this single-ring component.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.DerivedExtension.Tensor.FixedRight

variable {R S : Type u} [CommRing R] [CommRing S]

local notation "DR" => DerivedCategory (ModuleCat R)

end CategoryTheory.ModuleCat.DerivedExtension.Tensor.FixedRight
