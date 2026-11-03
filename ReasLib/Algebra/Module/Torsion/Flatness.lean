/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Flat.TorsionFree
public import ReasLib.RingTheory.Flatness.LocallyFree.Finite
import Mathlib.Tactic.CrossRefAttribute

/-!
# Flatness criteria for torsion-free modules

This leaf exposes torsion-freeness, rather than vanishing of the torsion submodule, on the public
side of the standard Bezout and Dedekind flatness criteria. It also packages the finite
locally-free consequence over a Dedekind domain.

@stack 0539
@stack 0AUW
-/

@[expose] public section

universe u v

namespace Module.Flat

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]

-- Proof strategy: combine `flat_iff_torsion_eq_bot_of_isBezout` with
-- `Submodule.isTorsionFree_iff_torsion_eq_bot`.

-- Proof strategy: combine `IsDedekindDomain.flat_iff_torsion_eq_bot` with
-- `Submodule.isTorsionFree_iff_torsion_eq_bot`.

end Module.Flat

namespace Module.FiniteLocallyFree

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]

-- Proof strategy: obtain flatness from `Module.Flat.iff_isTorsionFree_of_isDedekindDomain`, use
-- Noetherianity to construct `Module.FinitePresentation R M`, and apply
-- `Module.FiniteLocallyFree.of_finitePresentation_of_flat`.

end Module.FiniteLocallyFree
