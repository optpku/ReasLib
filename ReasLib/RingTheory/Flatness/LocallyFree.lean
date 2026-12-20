/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.GroupTheory.MonoidLocalization.Away
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Ideal.Basic
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Locally Free Modules

A module over a commutative semiring is locally free if it becomes free after localizing at elements
of a cover of `Spec R`.

## Main definitions

* `Module.LocallyFree` — locally free module.
* `Module.FiniteLocallyFree` — finite locally free module.
* `Module.FiniteLocallyFreeOfRank` — finite locally free of constant rank.
-/

universe u v w

namespace Module

section

variable (R : Type u) (M : Type v) [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- An `R`-module is locally free if some standard-open cover of
`Spec R` trivializes it as a free module after localization. -/
@[stacks 00NW]
class LocallyFree : Prop where
  /-- A standard-open cover on which the localized module is free. -/
  exists_standardOpen_cover :
    ∃ s : Set R, Ideal.span s = ⊤ ∧
      ∀ f ∈ s, Module.Free (Localization.Away f) (LocalizedModule.Away f M)

/-- An `R`-module is finite locally free if some standard-open
cover of `Spec R` trivializes it as a finite free module after localization. -/
@[stacks 00NW]
class FiniteLocallyFree : Prop where
  /-- A standard-open cover on which the localized module is finite free. -/
  exists_standardOpen_cover :
    ∃ s : Set R, Ideal.span s = ⊤ ∧
      ∀ f ∈ s,
        Module.Free (Localization.Away f) (LocalizedModule.Away f M) ∧
          Module.Finite (Localization.Away f) (LocalizedModule.Away f M)

/-- An `R`-module is finite locally free of rank `r` if some
standard-open cover identifies each localization with `(Localization.Away f)^r`. -/
@[stacks 00NW]
class FiniteLocallyFreeOfRank (r : ℕ) : Prop where
  /-- A standard-open cover on which the localized module has constant rank `r`. -/
  exists_standardOpen_cover :
    ∃ s : Set R, Ideal.span s = ⊤ ∧
      ∀ f ∈ s,
        Nonempty
          ((LocalizedModule.Away f M) ≃ₗ[Localization.Away f] (Fin r → Localization.Away f))

namespace FiniteLocallyFree

end FiniteLocallyFree

namespace LocallyFree

end LocallyFree

namespace FiniteLocallyFreeOfRank

end FiniteLocallyFreeOfRank

namespace FiniteLocallyFree

end FiniteLocallyFree

end

end Module
