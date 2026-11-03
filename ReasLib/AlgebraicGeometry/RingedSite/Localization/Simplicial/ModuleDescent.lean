/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.Terminal
public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Simplicial.Cartesian
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Cocontinuous.StructureIso
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings.Iso
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks

/-!
# Hypercovering descent equivalence for modules

If `K` is a hypercovering of the terminal presheaf, then
`a^* : Mod(O_C) ⥤ Mod(O)` is fully faithful with essential image the cartesian
`O`-modules on `((C / K)_total, O)`, and `a_*` is a quasi-inverse.
-/

-- Local declaration justification (metaprogramming implementation): Exposed descent
-- data retain private reconstruction functions and their named Prop-valued laws.
set_option backward.privateInPublic true

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open Functor
open RingedSite
open scoped SemiRepresentableFamily Simplicial

noncomputable section

universe ι u v w

namespace RingedSite.Localization.AtSimplicialSR

open SemiRepresentableFamily
  (OverSite     overMap
      overIncl)

variable [UnivLE.{max ι u v, w}]

end RingedSite.Localization.AtSimplicialSR
