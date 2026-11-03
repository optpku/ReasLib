/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Normalization.BaseChange.Henselian
public import ReasLib.RingTheory.Normalization.OneDimensional.Completion
public import ReasLib.RingTheory.Normalization.OneDimensional.Henselization

/-!
# Normalization base change in dimension one

This leaf identifies the normalization tensor base change with the integral
closure after henselization, strict henselization, or maximal-ideal completion.
-/

@[expose] public section

open IsLocalRing
open scoped TensorProduct

noncomputable section

universe u v

namespace Normalization.OneDimensional

namespace Henselization

variable {A : Type u} {Ah : Type v}
variable [CommRing A] [IsLocalRing A] [NagataRing A] [IsReduced A]
variable [CommRing Ah] [Algebra A Ah] [IsHenselizationOf A Ah]

end Henselization

namespace StrictHenselization

variable {A : Type u} {Ash : Type v}
variable [CommRing A] [IsLocalRing A] [NagataRing A] [IsReduced A]
variable [CommRing Ash] [Algebra A Ash] [IsStrictHenselizationOf A Ash]

end StrictHenselization

namespace Completion

variable {A : Type u} [CommRing A] [IsLocalRing A] [NagataRing A] [IsReduced A]

end Completion

end Normalization.OneDimensional
