/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Localization
public import ReasLib.CategoryTheory.Limits.Over.FiniteLimits
public import ReasLib.CategoryTheory.Sites.Hypercovering.Slice
public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Simplicial.ModuleDescent

/-!
# Module descent for hypercoverings of objects

Module descent on the localized ringed site identifies modules on the slice
with cartesian modules on the total site of an object hypercovering.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open Functor
open RingedSite
open scoped SemiRepresentableFamily Simplicial

noncomputable section

universe ι u v w

namespace RingedSite.Hypercovering

open SemiRepresentableFamily
  (OverSite     overMap)

section Terminal

open Localization.AtSimplicialSR

variable [UnivLE.{max ι u v, w}]

end Terminal

variable (U : X) 
variable [UnivLE.{max ι u v, w}]

end RingedSite.Hypercovering
