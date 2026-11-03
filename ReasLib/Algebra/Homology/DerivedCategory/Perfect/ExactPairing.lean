/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Perfect.Duality
public import ReasLib.CategoryTheory.Monoidal.Duality.Dualizable
import Mathlib.Tactic.CrossRefAttribute

/-!
# Perfectness from an exact pairing

An exact left-duality pairing in the derived category of a ring forces the paired object to be
perfect.  The tensor-unit comparison is explicit because the selected derived presentation need
not be definitionally the monoidal unit.

@stack 0FNS
-/

@[expose] public section

noncomputable section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open CategoryTheory.DerivedCategory.InternalHom

universe u

namespace CategoryTheory.DerivedCategory.IsPerfect

variable {R : Type u} [CommRing R]
variable [MonoidalCategory (DerivedCategory (ModuleCat R))]

-- Proof strategy: use `hpair` to identify the represented Hom functor of `M` with the tensor of
-- the represented Hom functor of the compact unit by `N`; tensoring by a left dual preserves
-- coproducts, hence `M` is compact, and the perfect/compact characterization of `D(R)` concludes.

end CategoryTheory.DerivedCategory.IsPerfect

namespace CategoryTheory.DerivedCategory

variable {R : Type u} [CommRing R]
variable [MonoidalCategory (DerivedCategory (ModuleCat R))]
variable [BraidedCategory (DerivedCategory (ModuleCat R))]

local notation "DMod" => DerivedCategory (ModuleCat R)

-- Proof strategy: the forward implication applies `IsPerfect.of_exactPairing` to a chosen left
-- dual.  For the reverse implication, use the canonical derived dual `dual M`, the closed
-- comparison `C`, and the unit isomorphism `s` to construct its exact pairing with a perfect `M`.

-- Proof strategy: rewrite existence of an `ExactPairing N M` as left dualizability of `M`, then
-- apply `isLeftDualizable_iff_isPerfect`; in the reverse direction use the canonical derived dual
-- as the witness rather than choosing an unrelated object.

namespace Perfect.Duality

end Perfect.Duality

end CategoryTheory.DerivedCategory
