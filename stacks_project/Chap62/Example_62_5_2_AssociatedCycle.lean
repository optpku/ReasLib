/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedCycle.FiberFamily

/-!
# Associated cycle families of quasi-coherent modules

This file associates to a quasi-coherent finite-type module of bounded fibrewise
support dimension the family of `r`-cycles on the scheme-theoretic fibres given
by the associated cycle of each fibre pullback.
-/

open CategoryTheory AlgebraicGeometry

universe u

/- The promoted shared API is re-exported here for source-facing compatibility. -/
#check (Scheme.Hom.fiberModule :
  {X S : Scheme.{u}} → (f : X ⟶ S) → (F : X.Modules) → (s : S) →
    (f.fiber s).Modules)

#check (Scheme.Hom.fiberModuleSupportDimensionLE :
  {X S : Scheme.{u}} → (f : X ⟶ S) → (F : X.Modules) → (r : ℕ) → Prop)

