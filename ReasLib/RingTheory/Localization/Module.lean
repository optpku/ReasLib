/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Flat.Localization

/-!
# Localization of modules and flatness

For a submonoid `S` of a commutative ring `A`, `Localization.moduleEquivTensorProduct`
identifies the localization of an `A`-module `M` with the extension of scalars
`Localization S ⊗[A] M` as modules over `Localization S`.
`Localization.flatModule` shows that `Localization S` is flat over `A`.
-/

@[expose] public section

universe u v

open scoped TensorProduct

namespace Localization

variable {A : Type u} [CommRing A]

/-- The localization of an `A`-module at `S` is canonically linearly equivalent over
`Localization S` to scalar extension `Localization S ⊗[A] M`. -/
noncomputable def moduleEquivTensorProduct (S : Submonoid A) (M : Type v)
    [AddCommGroup M] [Module A M] :
    LocalizedModule S M ≃ₗ[Localization S] Localization S ⊗[A] M :=
  LocalizedModule.equivTensorProduct S M

/-- The localization of a commutative ring at any submonoid is flat as a module
over the original ring. -/
theorem flatModule (S : Submonoid A) : Module.Flat A (Localization S) :=
  IsLocalization.flat (Localization S) S

end Localization
