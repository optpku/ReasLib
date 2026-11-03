/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.ModuleAdjunction
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous
public import ReasLib.CategoryTheory.Sites.Family.Simplicial.Cartesian
public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Simplicial

/-!
# Cartesian modules on a ringed total localization

An `O`-module on `((C / K)_total, O)` is cartesian when every simplex-operator comparison
`f_φ^* F_m ⟶ F_n` is an isomorphism. Inverse and direct image of modules along the ringed
augmentation `a` are `toAmbient.modulePullback` and `toAmbient.modulePushforward`.
-/

-- Local declaration justification (metaprogramming implementation): Exposed module
-- comparisons retain private component data and private Prop-valued linearity laws.
set_option backward.privateInPublic true

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open Functor Grothendieck
open RingedSite
open scoped SemiRepresentableFamily Simplicial

noncomputable section

universe ι u v w

namespace RingedSite.Localization.AtSimplicialSR

open SemiRepresentableFamily
  (OverSite    
      overMap )

variable [UnivLE.{max ι u v, w}]

end RingedSite.Localization.AtSimplicialSR
