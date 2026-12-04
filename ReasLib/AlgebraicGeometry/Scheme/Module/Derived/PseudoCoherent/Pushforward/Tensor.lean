/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.Cohomology
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Pushforward.Perfect.Tensor

/-!
# Derived pushforward and tensor for pseudo-coherent complexes

This module collects the cohomology sheaf and quasi-coherence interfaces for
pseudo-coherent complexes and the imports for studying their derived global sections.
It also reexports the perfect-complex framework for derived pushforward and tensor products.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.DerivedCategory
open CategoryTheory.Limits
open AlgebraicGeometry.RingedSpace.ModuleDerived
open DerivedTensor.Right.Monoidal
open RingedSite.Hom.DerivedAdjunction

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived

end AlgebraicGeometry.Scheme.ModuleDerived
