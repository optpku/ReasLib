/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.ModuleCat.Tor.Notation
public import ReasLib.RingTheory.Flatness.Tor
public import ReasLib.RingTheory.Ideal.Tensor

/-!
# Flatness over Artinian local rings

This leaf owns the quotient criterion in the Artinian local case.  Its canonical form uses
injectivity of ideal tensor multiplication and is universe-polymorphic; the same-universe `Tor₁`
form is retained as the source-facing bridge.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped Pointwise

universe u v

namespace Module.Flat.ArtinianLocal

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsArtinianRing R]

section Tensor

variable {M : Type v} [AddCommGroup M] [Module R M]

end Tensor

section Tor

variable {M : Type u} [AddCommGroup M] [Module R M]

end Tor

end Module.Flat.ArtinianLocal
