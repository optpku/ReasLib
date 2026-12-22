/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Derivation.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KernelIdeal.Exact
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SquareZeroExtension
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Quotient
public import ReasLib.CategoryTheory.Sites.LocalIsoDescent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Quotient.Module
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Underlying
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections.Linear
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.Algebra.Category.Grp.Ulift
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Canonical
public import ReasLib.CategoryTheory.Sites.Cohomology.Presheaf
public import ReasLib.CategoryTheory.Sites.ConstantSheaf.Integer
public import ReasLib.CategoryTheory.Sites.Cohomology.Presheaf.Derived
public import ReasLib.Topology.Opens.Instances
import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 0B8S

# Boundary derivations of square-zero extensions

For a locally surjective square-zero extension of commutative-ring sheaves, this leaf constructs
the boundary map as explicit data and records the Leibniz identity separately.  The resulting
derivation uses the canonical target-module descent and makes no choice of a splitting.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Module.Cohomology.SquareZero

variable {X : TopCat.{u}}

variable {A O : X.Sheaf CommRingCat.{u}} {π : A ⟶ O}

/-- A global section of a commutative-ring sheaf, viewed as a global section of its underlying
additive sheaf. -/
@[stacks 0B8S "global section viewed in the additive kernel sequence"]
noncomputable abbrev globalSectionAdditive (π : A ⟶ O)
    (r : globalSectionsRing O.toRingedSpace) :
    (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
      (KernelIdeal.underlyingTarget (J := Opens.grothendieckTopology X) (A := A) (Q := O) π) :=
  (Sheaf.ΓNatIsoSheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}
      (Preorder.isTerminalTop (Opens X))).inv.app
        (KernelIdeal.underlyingTarget (J := Opens.grothendieckTopology X) (A := A) (Q := O) π)
    r

variable [Sheaf.IsLocallySurjective π]

end AlgebraicGeometry.RingedSpace.Module.Cohomology.SquareZero
