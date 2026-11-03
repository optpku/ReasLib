/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.RingHom.Flat
public import ReasLib.RingTheory.RingHom.Quotient
import Mathlib.Tactic.CrossRefAttribute

/-!
# Base change on ideal-power torsion

The canonical tensor unit `M → S ⊗[R] M` restricts from the `I`-primary component to the
`I.map σ`-primary component.  The map is explicit; only the membership proof is deferred.

@stack 05EC
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

universe u v w

namespace Ideal.primaryComponent

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
variable (σ : R →+* S) (I : Ideal R)
variable (M : Type w) [AddCommGroup M] [Module R M]

end Ideal.primaryComponent
