/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.BeauvilleLaszlo.Faithful
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite modules over Beauville-Laszlo covers

Finite generation is detected after base change to the product of a
compatible target ring and the away localization.

@stack 0BNN
-/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace LocalizedModule.Away.BeauvilleLaszlo

variable {R : Type u} [CommRing R]
variable {R' : Type v} [CommRing R']

end LocalizedModule.Away.BeauvilleLaszlo
