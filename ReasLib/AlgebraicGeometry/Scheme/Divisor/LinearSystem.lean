/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.VectorSpace
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.CurveDegree
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.LinearEquivalence
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Relative.AbelMap
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Relative.Components
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve
public import ReasLib.AlgebraicGeometry.Hilbert.SmoothProperCurve

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

namespace CompleteLinearSystem

end CompleteLinearSystem

end AlgebraicGeometry.Scheme.IdealSheafData
