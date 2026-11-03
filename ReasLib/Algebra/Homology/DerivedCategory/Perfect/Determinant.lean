/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Determinant.CanonicalElement
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect.Subcategory
public import ReasLib.Algebra.Homology.DerivedCategory.TorAmplitude
public import ReasLib.RingTheory.PicardGroup.Invertible
import Mathlib.Tactic.CrossRefAttribute

/-!
# Determinants of perfect complexes with Tor-amplitude in `[-1, 0]`

The determinant line, its functoriality, and the canonical rank-zero element form one coherent
choice. They are therefore bundled in `Determinant`; the existence theorem is a proposition, so
the library does not install an arbitrary representative-dependent choice as global data.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.ObjectProperty

universe u

namespace CategoryTheory.PerfectDerived

namespace TorNegOneZero

variable (R : Type u) [CommRing R]

namespace Determinant

end Determinant

-- Proof strategy: choose two-term finite-projective representatives for objects
-- of Tor-amplitude `[-1, 0]`, compare representatives through admissible common
-- refinements, and use `map_comp`, `equiv_eq_of_perturbation`, and
-- `equiv_canonical` to prove functoriality and representative independence.

end TorNegOneZero

end CategoryTheory.PerfectDerived

end
