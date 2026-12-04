/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Completeness

/-!
# Derived completion on a ringed site

This module re-exports the imports for derived completeness on a ringed site. They cover
localization away from a section, the ideals of sections associated to an ideal sheaf,
and sequential homotopy limits characterized by Milnor triangles.
-/

@[expose] public section

open CategoryTheory SheafOfModules.RingedSite

noncomputable section

universe u v w z

namespace RingedSite.Hom.ModuleDerived

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {O : Sheaf J CommRingCat.{w}} [UnivLE.{max u v, z}]

namespace IsDerivedCompletion

end IsDerivedCompletion
end RingedSite.Hom.ModuleDerived
