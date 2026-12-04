/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import ReasLib.AlgebraicGeometry.NumericalType.Picard
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Model.ExactSequence
public import ReasLib.AlgebraicGeometry.Scheme.OverField.GlobalSections.Degree
public import ReasLib.AlgebraicGeometry.Scheme.SpecialFiber.IntersectionPairing
public import ReasLib.AlgebraicGeometry.Scheme.SpecialFiber.Weight

/-!
# Numerical Picard groups of models

This module re-exports the Picard map of a numerical type, whose matrix is obtained by
dividing each row of the intersection matrix by the corresponding component weight.
It also collects imports for Picard exact sequences, the intersection pairing on
special-fibre components, and the degrees of their global-sections algebras over the
residue field. The cohomology imports provide the action of global sections on scheme
cohomology.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry BigOperators

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.SpecialFiber

end AlgebraicGeometry.Scheme.Hom.SpecialFiber

namespace NumericalType

end NumericalType

namespace AlgebraicGeometry.Scheme.Hom

open SpecialFiber

end AlgebraicGeometry.Scheme.Hom
