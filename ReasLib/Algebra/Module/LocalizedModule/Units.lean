/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Localized modules with invertible denominators

This leaf records the universal property of a localization in the special
case where every denominator already acts invertibly on the module.  A
unit criterion is kept as a proposition; concrete equivalences require an
explicit `IsLocalizedModule` instance, so unfinished proof debt cannot enter
their data.

@stack 00EK
@stack 051T
-/

@[expose] public section

universe u v

namespace IsLocalizedModule

variable {R : Type u} [CommSemiring R]
variable {M : Type v} [AddCommMonoid M] [Module R M]
variable {N : Type v} [AddCommMonoid N] [Module R N]

end IsLocalizedModule

namespace LocalizedModule

variable {R : Type u} [CommSemiring R]
variable {M : Type v} [AddCommMonoid M] [Module R M]

/-- Tag `00EK`: when an explicitly supplied localization instance presents
`M` as its own localization at `S`, the canonical localized module is
`R`-linearly equivalent to `M`. -/
@[stacks 00EK "localized module identity localization equivalence"]
noncomputable def idLinearEquiv (S : Submonoid R)
    [IsLocalizedModule S (LinearMap.id : M →ₗ[R] M)] :
    LocalizedModule S M ≃ₗ[R] M :=
  IsLocalizedModule.linearEquiv S (LocalizedModule.mkLinearMap S M)
    (LinearMap.id : M →ₗ[R] M)

namespace Away

/-- Tag `00EK`: an explicitly supplied identity localization instance away
from `r` gives the canonical equivalence from `M_r` to `M`. -/
@[stacks 00EK "away localized module identity equivalence"]
noncomputable def idLinearEquiv (r : R)
    [IsLocalizedModule (Submonoid.powers r) (LinearMap.id : M →ₗ[R] M)] :
    LocalizedModule.Away r M ≃ₗ[R] M :=
  LocalizedModule.idLinearEquiv (Submonoid.powers r)

end Away

end LocalizedModule
