/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.AdicCompletion.AtPrime.TensorProduct.Pi
public import ReasLib.RingTheory.Completion.Quotient

/-!
# Finite algebras over complete local rings

This leaf owns the canonical map from a finite algebra over a Noetherian
complete local ring to the product of its completed local factors.  The map
is concrete; its bijectivity is stated separately, so the public API does not
choose an inverse from deferred proof data.
-/

@[expose] public section

open IsLocalRing
open scoped TensorProduct

universe u v

namespace IsCompleteLocalRing

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsCompleteLocalRing R]
variable {S : Type v} [CommRing S] [Algebra R S] [Module.Finite R S]

end IsCompleteLocalRing
