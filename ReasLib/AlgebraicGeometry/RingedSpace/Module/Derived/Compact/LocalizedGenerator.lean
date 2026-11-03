/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Dimension
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Flat.Generators
public import ReasLib.CategoryTheory.Preadditive.CompactObject

@[expose] public section

/-!
# Compact localized generators in the derived category

The underived localized generator is the lower-shriek extension `j_!𝒪_U`.  Its canonical
degree-zero realization is the source object for the open-cohomology compactness criterion.
-/

open CategoryTheory
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived

namespace LocalizedGenerator

end LocalizedGenerator

end AlgebraicGeometry.RingedSpace.ModuleDerived
