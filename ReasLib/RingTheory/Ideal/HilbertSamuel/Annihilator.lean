/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.KrullDimension.Module
public import ReasLib.RingTheory.Ideal.HilbertSamuel.Polynomial
public import ReasLib.RingTheory.Ideal.HilbertSamuel.Multiplicity
public import ReasLib.RingTheory.Module.Support.Annihilator
public import ReasLib.RingTheory.Module.Support.FiniteLength
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

universe u v

open scoped Pointwise

namespace Ideal.HilbertSamuel

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end Ideal.HilbertSamuel
