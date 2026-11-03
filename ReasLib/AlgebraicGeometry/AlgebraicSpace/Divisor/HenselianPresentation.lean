/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Ring.ULift
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.ExtensionComposition
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.InvertiblePullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Meromorphic.GenericSection
public import ReasLib.RingTheory.LocalRing.TameSymbol.TotalFractionRing
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.Transfer
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.MeromorphicFunction.Pullback.Criteria
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RationalFunction.GenericPoint
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Point.GenericPoint
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.Separation

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ResidueField.Morphism
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Divisor.HenselianLocalRing
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Meromorphic.Henselian

/-! # Henselian presentations of meromorphic sections along prime divisors -/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.MonoidalCategory Opposite PresheafOfModules
open Function Set Topology
open AlgebraicGeometry.AlgebraicSpace.FieldValuedPoint
open scoped nonZeroDivisors

noncomputable section

universe u v

namespace AlgebraicGeometry.AlgebraicSpace

namespace PrimeDivisor

section
variable {S : Scheme.{u}} {X : AlgebraicSpace S} [IsDecent X]

end

section
variable {S : Scheme.{u}} {X : AlgebraicSpace S} [IsDecent X]

end

section
variable {S : Scheme.{u}} {X : AlgebraicSpace S}
variable [IsLocallyNoetherian X] 

end

end PrimeDivisor

namespace MeromorphicSection

variable {S : Scheme.{u}} {X : AlgebraicSpace S} [IsDecent X]

end MeromorphicSection

namespace KeyFormulaPresentation

variable {S : Scheme.{u}} {X : AlgebraicSpace S} [IsDecent X]

namespace LocalPresentation

end LocalPresentation
end KeyFormulaPresentation

end AlgebraicGeometry.AlgebraicSpace
