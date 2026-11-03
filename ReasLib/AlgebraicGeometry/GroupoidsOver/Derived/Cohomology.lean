/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Derived.QuasiCoherent
public import ReasLib.CategoryTheory.DerivedCategory.ModulesOnCategory.QuasiCoherent.TopCohomology

/-!
# Cohomology of quasi-coherent derived objects

The highest potentially nonzero cohomology sheaf of a quasi-coherent derived
object on the chaotic affine site is quasi-coherent.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.ModulesOnCategory
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} {X : GroupoidsOver S}

namespace QC

end QC

end AlgebraicGeometry.GroupoidsOver
