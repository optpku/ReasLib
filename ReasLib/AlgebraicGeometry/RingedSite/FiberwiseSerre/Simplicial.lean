/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.FiberwiseSerre
public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Simplicial.Cartesian
public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Simplicial.ModuleDescent

/-!
# Total fiberwise Serre subcategory of a hypercovering

The weak Serre subcategory `A_total ⊂ Mod(O)` of cartesian `O`-modules on
`((C / K)_total, O)` whose degree-`n` restrictions lie in `A_{K_n}`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.ObjectProperty
open RingedSite
open RingedSite.Hom
open RingedSite.Localization
open scoped SemiRepresentableFamily Simplicial

noncomputable section

universe ι wι u v w

namespace RingedSite.FiberwiseSerre

open SemiRepresentableFamily
  (OverSite     overMap
    overIncl)

open RingedSite.Localization.AtSimplicialSR
open RingedSite.Localization.AtSR

variable [UnivLE.{max u v, w}]

section Simplicial

variable [UnivLE.{max ι u v, w}]

end Simplicial

section Hypercovering

variable [UnivLE.{max ι u v, w}]

end Hypercovering

end RingedSite.FiberwiseSerre

end
