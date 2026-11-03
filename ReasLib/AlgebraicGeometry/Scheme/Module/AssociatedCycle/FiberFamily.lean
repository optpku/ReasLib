/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberCycleFamily
public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedCycle.Relative
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiberSupportDimension
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.LocalGeneration
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pullback

/-!
# Associated cycle families of quasi-coherent modules

This file associates to a quasi-coherent finite-type module of bounded fibrewise
support dimension the family of `r`-cycles on the scheme-theoretic fibres given
by the associated cycle of each fibre pullback.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}}

/-- The pullback of a module to the scheme-theoretic fibre over `s`. -/
noncomputable abbrev fiberModule (f : X ⟶ S) (F : X.Modules) (s : S) :
    (f.fiber s).Modules :=
  (Modules.pullback (f.fiberι s)).obj F

/-- The fibrewise bound `dim(Supp(F_s)) ≤ r` on a module. -/
def fiberModuleSupportDimensionLE (f : X ⟶ S) (F : X.Modules) (r : ℕ) : Prop :=
  ∀ s : S, Modules.fiberSupportDimension f F s ≤ (r : WithBot ℕ∞)

end AlgebraicGeometry.Scheme.Hom
