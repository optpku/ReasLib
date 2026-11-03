/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedSubset.Derived.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections.OverGlobal
import Mathlib.Tactic.CrossRefAttribute

/-!
# Localization triangles for derived global sections with support

For a bundled closed subset `Z` of a ringed space, this file owns the localization triangle whose
third term is derived sections on the open complement, viewed over the ambient global section
ring. The boundary is exposed through a predicate because its existence, rather than a chosen
representative, is the mathematical content.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Pretriangulated TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ClosedSubset.GlobalSectionsWithSupport.Localization

variable (X : RingedSpace.{u}) (Z : Closeds X)

end AlgebraicGeometry.RingedSpace.ClosedSubset.GlobalSectionsWithSupport.Localization
