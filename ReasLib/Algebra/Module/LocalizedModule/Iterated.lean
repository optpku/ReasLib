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
# Iterated Localizations of Modules

This leaf owns the canonical map from a module localized successively at two
submonoids to the localization at their supremum.  It deliberately separates
that concrete map from the proposition that it is an equivalence, so no
unproved localization property is installed as a global instance.

@stack 051T
-/

@[expose] public section

universe u v

namespace LocalizedModule

variable {R : Type u} [CommSemiring R]

/-- Tag `051T`: the canonical map from a module to its localization first at
`T` and then at `S`. -/
@[stacks 051T "iterated localized module map"]
noncomputable def iteratedMkLinearMap
    (S T : Submonoid R) (M : Type v) [AddCommMonoid M] [Module R M] :
    M →ₗ[R] LocalizedModule S (LocalizedModule T M) :=
  (LocalizedModule.mkLinearMap S (LocalizedModule T M)).comp
    (LocalizedModule.mkLinearMap T M)

/-- Tag `051T`: the canonical comparison from a module localized first at
`T` and then at `S` to its localization at `S ⊔ T`. -/
@[stacks 051T "iterated localized module comparison"]
noncomputable def iteratedToSup
    (S T : Submonoid R) (M : Type v) [AddCommMonoid M] [Module R M] :
    LocalizedModule S (LocalizedModule T M) →ₗ[R] LocalizedModule (S ⊔ T) M :=
  LocalizedModule.lift S
    (LocalizedModule.liftOfLE T (S ⊔ T) (le_sup_right : T ≤ S ⊔ T))
      (fun s ↦ IsLocalizedModule.map_units
      (LocalizedModule.mkLinearMap (S ⊔ T) M)
      ⟨s.1, (le_sup_left : S ≤ S ⊔ T) s.2⟩)

/-- Tag `051T`: the linear equivalence from an iterated localization to the
localization at the supremum, constructed from an explicitly supplied
bijectivity witness. -/
@[stacks 051T "iterated localized module comparison equivalence"]
noncomputable def iteratedToSupEquiv
    (S T : Submonoid R) {M : Type v} [AddCommMonoid M] [Module R M]
    (h : Function.Bijective (iteratedToSup S T M)) :
    LocalizedModule S (LocalizedModule T M) ≃ₗ[R] LocalizedModule (S ⊔ T) M :=
  LinearEquiv.ofBijective (iteratedToSup S T M) h

end LocalizedModule
