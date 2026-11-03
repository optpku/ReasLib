/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Relative.FlatModel.Bounded
public import ReasLib.Algebra.Homology.HomotopyCategory.Bounded.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FlatOver
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Relative
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Relative.FiniteType

/-!
# Bounded local models for relative perfectness

The Lieblich condition gives a local bounded model whose terms are flat over the base and
finitely presented over the source. For flat locally finitely presented morphisms, this
condition agrees with the standard and locally-finite-type notions of relative perfectness.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived

variable {X S : Scheme.{u}}

end AlgebraicGeometry.Scheme.ModuleDerived
