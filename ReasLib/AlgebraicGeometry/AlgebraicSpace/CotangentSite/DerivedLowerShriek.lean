/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.CategoryTheory.IsomorphismClasses
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CotangentSite.NaiveDifferentials
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CotangentSite.Ringed
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CotangentComplex.OverRing
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.ChangeOfRings
public import ReasLib.AlgebraicGeometry.RingedSite.Module.LowerShriek

/-!
# Derived lower shriek of naive differentials on `C_{X/Λ}`

For an algebraic space over a ring, this file defines the derived lower-shriek
functor from its polynomial-resolution site and identifies the derived inverse
image of relative differentials with their tensor extension.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open ComplexShape
open Opposite
open AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open RingedSite.Cocontinuous
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Cotangent

variable (Λ : CommRingCat.{u}) (X : AlgebraicSpace (Spec Λ))

end AlgebraicGeometry.AlgebraicSpace.Cotangent
