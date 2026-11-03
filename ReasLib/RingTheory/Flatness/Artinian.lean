/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Flatness.Nilpotent

/-!
# Flatness over Artinian Bases

This leaf owns the Artinian specialization of the nilpotent flatness criterion.  The source
presentation is retained as the canonical tensor-product statement, while the Jacobson-radical
argument remains proof debt on the proposition-valued theorem only.
-/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace Module.Flat.Artinian

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
variable [Algebra R S] [IsArtinianRing R]
variable {M : Type w} [AddCommGroup M] [Module R M]

end Module.Flat.Artinian
