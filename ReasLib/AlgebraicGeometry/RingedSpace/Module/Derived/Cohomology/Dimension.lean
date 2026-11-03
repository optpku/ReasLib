/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.CategoryTheory.Abelian.Functor.CohomologicalDimension

@[expose] public section

/-!
# Cohomological dimension of module sections

This module specializes the functorial cohomological-dimension API to module-valued sections on
an open subset of a ringed space.  The top-open specialization is the corresponding global
module-cohomological dimension of the ringed space.
-/

open CategoryTheory
open CategoryTheory.Limits
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

namespace ModuleCohomology

end ModuleCohomology

namespace Module

end Module

end AlgebraicGeometry.RingedSpace
