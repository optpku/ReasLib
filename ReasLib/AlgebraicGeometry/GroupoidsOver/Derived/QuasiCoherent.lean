/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.AffineSite
public import ReasLib.CategoryTheory.DerivedCategory.ModulesOnCategory.QuasiCoherent.ChaoticClosure

/-!
# Quasi-coherent derived objects on a category fibred in groupoids

`QC(𝒳)` is the comparison-map full subcategory `QC(𝒳_affine, 𝒪)` of derived
modules on the chaotic affine site with its restricted structure sheaf.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.ObjectProperty
open CategoryTheory.ModulesOnCategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} (X : GroupoidsOver S)

namespace QC

end QC

end AlgebraicGeometry.GroupoidsOver
