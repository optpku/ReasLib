/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Stalk
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Localization
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived stalks of module sheaves on ringed sites

An exact module-stalk functor acts on unbounded derived categories through the canonical
`Functor.mapDerivedCategory` construction.
-/

@[expose] public section

-- Local instance justification (defeq pin): moduleStalkFunctor has the commutative-ring-sheaf source presentation, and mapDerivedCategory must use the same named standard quotient as the displayed ModuleDerived source.

open CategoryTheory

noncomputable section

universe u v w

namespace CategoryTheory.GrothendieckTopology.Point

variable {C : Type u} [Category.{v} C] [LocallySmall.{w} C]
variable {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [UnivLE.{max u v, w}]

end CategoryTheory.GrothendieckTopology.Point
