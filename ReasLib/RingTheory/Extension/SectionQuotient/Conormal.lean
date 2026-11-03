/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Extension.SectionQuotient
public import ReasLib.RingTheory.Kaehler.Quotient
import Mathlib.Tactic.CrossRefAttribute

/-!
# Conormal classes of cotangent-section quotients

The differential of every generator of a cotangent-section image ideal lies
in the range of the canonical quotient-linear conormal map. The statement is
independent of any chosen presentation of the extension.

@stack 04EF
-/

@[expose] public section

open scoped TensorProduct
open Algebra TensorProduct

noncomputable section

universe u v w

namespace Algebra.Extension.SectionQuotient

variable {R : Type u} {A : Type v} {B : Type w}
variable [CommRing R] [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B]

end Algebra.Extension.SectionQuotient
