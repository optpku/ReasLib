/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Bounded.Local
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.PseudoCoherent
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FlatMorphism
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TorDimension.Morphism
public import ReasLib.CategoryTheory.Monoidal.Closed.LaxMonoidal.Dualizable
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived pullback and internal Hom

The comparison morphism is the canonical one attached to the strong monoidal derived pullback
functor.  Perfectness, flat pseudo-coherence, and finite Tor dimension give three independent
criteria for its invertibility.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.modulePullbackDerived.InternalHom

variable {X Y : RingedSpace.{u}}
variable [MonoidalCategory (ModuleDerived X)] [MonoidalClosed (ModuleDerived X)]
variable [MonoidalCategory (ModuleDerived Y)] [MonoidalClosed (ModuleDerived Y)]
variable (f : X ⟶ Y) 

end AlgebraicGeometry.RingedSpace.modulePullbackDerived.InternalHom
