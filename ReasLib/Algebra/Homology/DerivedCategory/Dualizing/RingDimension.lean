/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleEmbedding
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Coextension
public import ReasLib.Topology.Specialization.Dimension
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.EssentiallyFiniteType
public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Localization
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Normalized.ZeroDimensional
public import ReasLib.RingTheory.KrullDimension.Prime
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.FiniteCoextension
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Uniqueness
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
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
