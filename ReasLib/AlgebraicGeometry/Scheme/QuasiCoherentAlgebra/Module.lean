/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Basic

/-!
# Modules over quasi-coherent algebra sheaves

This file relates quasi-coherence of a module over an algebra sheaf on a scheme to
quasi-coherence after restricting scalars to the structure sheaf.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open SheafOfModules.RingedSite

universe u

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}}

namespace QcAlgebraUnder

/-- The category of module sheaves over the coefficient algebra of a quasi-coherent
algebra sheaf. -/
abbrev Modules (A : S.QcAlgebraUnder) :=
  ringedSiteModuleCategory (Opens.grothendieckTopology S) A.obj.right

/-- The object property selecting quasi-coherent modules over a quasi-coherent
algebra sheaf. -/
abbrev quasiCoherentModuleProperty (A : S.QcAlgebraUnder) :
    ObjectProperty A.Modules :=
  fun ℱ ↦ ℱ.IsQuasicoherent

/-- The category of quasi-coherent modules over a quasi-coherent algebra sheaf. -/
abbrev QCoh (A : S.QcAlgebraUnder) :=
  A.quasiCoherentModuleProperty.FullSubcategory

namespace QCoh

/-- The inclusion of quasi-coherent modules over an algebra sheaf into all modules
over that algebra sheaf. -/
abbrev inclusion (A : S.QcAlgebraUnder) : A.QCoh ⥤ A.Modules :=
  A.quasiCoherentModuleProperty.ι

end QCoh

end QcAlgebraUnder

section RestrictionAlong

variable {𝒜 : Sheaf (Opens.grothendieckTopology S) CommRingCat.{u}}
variable (α : S.sheaf ⟶ 𝒜)
variable (h𝒜 : ((restrictionAlong α).obj
  (unitModule (Opens.grothendieckTopology S) 𝒜)).IsQuasicoherent)

include h𝒜

end RestrictionAlong

end AlgebraicGeometry.Scheme
