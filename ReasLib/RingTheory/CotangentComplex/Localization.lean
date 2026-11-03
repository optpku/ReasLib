/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CotangentComplex.Transitivity
public import ReasLib.AlgebraicGeometry.RingedSite.Cotangent.DerivedBaseChange
public import ReasLib.RingTheory.CotangentComplex.Polynomial
public import Mathlib.RingTheory.Localization.Defs

/-!
# Localization of the cotangent complex

For compatible ring maps `A → A' → B`, invertibility of the canonical derived-tensor
comparison `B ⊗[A]^L A' → B` implies invertibility of the canonical comparison
`L_{B/A} ⟶ L_{B/A'}` in the derived category of `B`-modules.

For compatible localizations `Aₛ` of `A` at `S` and `Bₜ` of `B` at `T`, the
canonical comparison identifies `L_{Bₜ/Aₛ}` with `L_{B/A} ⊗_B Bₜ` in `D(Bₜ)`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open RingedSite.Cotangent.Functoriality

universe u

namespace Algebra.CotangentComplex

end Algebra.CotangentComplex
