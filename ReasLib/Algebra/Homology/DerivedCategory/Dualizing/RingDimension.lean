/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.DimensionFunction
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.EssentiallyFiniteType
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.MinimalPrime
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.ResidueField
public import ReasLib.RingTheory.Catenary.Universally
public import ReasLib.RingTheory.KrullDimension.Finite
public import ReasLib.Topology.Specialization.Dimension.Catenary

/-!
# Imports for dualizing complexes and ring dimension

This module groups the dualizing-complex imports for dimension functions,
essentially finite type maps, minimal primes, and residue fields. It also
exports finite Krull dimension and catenarity for rings and specialization
orders.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.IsDualizingComplex

end CategoryTheory.DerivedCategory.IsDualizingComplex
