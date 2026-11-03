/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Hypercovering.ModuleDescent

/-!
# Module descent for a hypercovering of an object

The object-hypercover module descent equivalence is available through the
shared mathematical owner.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open RingedSite
open scoped SemiRepresentableFamily Simplicial

noncomputable section

universe ι u v w

open RingedSite.Hypercovering
open SemiRepresentableFamily
  (OverSite     overMap)

variable (U : X) 
variable [UnivLE.{max ι u v, w}]

