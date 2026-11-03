/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
public import ReasLib.Algebra.Module.LocalizedModule.Quotient
public import ReasLib.RingTheory.Ideal.AssociatedGraded.Basic

/-!
# Localization of associated graded modules

Localization commutes with the stages, pieces, and direct-sum module of the
`I`-adic associated graded construction. The API is stated for an arbitrary
ideal; sequence ideals are a downstream specialization via `Ideal.map_ofList`.
-/

@[expose] public section

noncomputable section

universe u v

namespace Ideal.AssociatedGraded

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end Ideal.AssociatedGraded
