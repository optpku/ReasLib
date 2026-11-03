/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.QuasiSeparated
public import Mathlib.Topology.Spectral.Prespectral
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Dimension
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Bounded
public import ReasLib.CategoryTheory.Preadditive.CompactObject.Relative

@[expose] public section

/-!
# Compactness of perfect derived modules

This leaf owns the two compactness statements for perfect complexes on quasi-compact,
quasi-separated ringed spaces with a basis of quasi-compact opens.  Relative compactness tests
ambient coproducts whose apex is bounded below; it does not form coproducts in the bounded-below
subcategory.
-/

open CategoryTheory
open DerivedCategory.TStructure
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived

variable {X : RingedSpace.{u}}
variable [CompactSpace X.carrier] [PrespectralSpace X.carrier]
variable [QuasiSeparatedSpace X.carrier]

end AlgebraicGeometry.RingedSpace.ModuleDerived
