/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import ReasLib.RingTheory.AdicCompletion.Principal
import Mathlib.Tactic.CrossRefAttribute

/-!
# Tensor faithfulness for Beauville-Laszlo covers

Compatible positive principal-power quotients make the two-branch module
`R' × R_f` tensor-faithful over `R`.

@stack 0BNL
-/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace LocalizedModule.Away.BeauvilleLaszlo

variable {R : Type u} [CommRing R]
variable {R' : Type v} [CommRing R']

end LocalizedModule.Away.BeauvilleLaszlo
