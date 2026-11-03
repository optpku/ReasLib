/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Descent
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor.ChangeOfRings
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect.ExactPairing
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Monoidal
public import ReasLib.CategoryTheory.DerivedCategory.TruncationSplitting
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.RingTheory.Finiteness.Projective
public import ReasLib.RingTheory.PicardGroup.Invertible
import Mathlib.Tactic.CrossRefAttribute

/-!
# Invertible objects in derived categories of modules

This leaf owns the localization criterion for invertibility, its perfectness consequence, and the
resulting cohomological and ring-product decompositions.  The ambient tensor model and tensor-unit
comparison are explicit, so categorical invertibility is tied to the canonical derived tensor
product used by localization.

@stack 0FNT
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped DerivedTensorWithAlgebra

universe u

namespace DerivedCategory

variable {R : Type u} [CommRing R]
variable [MonoidalCategory (DerivedCategory (ModuleCat R))]
variable [BraidedCategory (DerivedCategory (ModuleCat R))]

local notation "DMod" => DerivedCategory (ModuleCat R)
local notation "DModAway[" f "]" => DerivedCategory (ModuleCat (Localization.Away f))
local notation "ringSingleAway[" f "]" =>
  (ModuleCat.single0 (ModuleCat.of (Localization.Away f) (Localization.Away f)) : DModAway[f])

-- Proof strategy: derived base change preserves tensor inverses, and an invertible perfect object
-- over a local ring has one rank-one cohomology module in a single degree.  Spread this local
-- description to a principal open neighborhood; conversely glue the local tensor inverses and
-- use Zariski-local detection of isomorphisms for the evaluation map.

-- Proof strategy: choose a tensor inverse of `M`, turn the two inverse isomorphisms into an
-- `ExactPairing`, and apply `CategoryTheory.DerivedCategory.IsPerfect.of_exactPairing` with the
-- explicit tensor-unit comparison `s`.

namespace Invertible

-- Proof strategy: first obtain perfectness and bounded cohomological amplitude.  The local
-- invertibility criterion makes the supports of distinct cohomology degrees disjoint, so the
-- relevant truncation triangles split; iterate the splitting across the finite amplitude.

-- Proof strategy: perfectness gives finite presentation of each cohomology module, while the
-- local shift criterion makes every localization either zero or free of rank one.  Apply the
-- local criterion for finite projectivity to these localized modules.

-- Proof strategy: use the finite amplitude and the clopen, pairwise-disjoint supports of the
-- finite-projective cohomology modules to obtain orthogonal idempotents and the product
-- decomposition of `R`.  Restrict each cohomology module to its factor, where the local
-- rank-one criterion makes it invertible, and use boundedness outside `[a, b]`.

end Invertible

end DerivedCategory
