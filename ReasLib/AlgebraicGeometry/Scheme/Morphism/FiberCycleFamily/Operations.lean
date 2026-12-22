/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.AssociatedCycle
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFunction.FlatCompatibility
public import ReasLib.Topology.IrreducibleCloseds.Soberification.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat.Over.Composition
import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.ResidueField
import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.Comparison

/-!
# Operations on families of cycles on fibres

This file defines base change, restriction, flat pullback, and proper
pushforward of a family of cycles on scheme-theoretic fibres, by applying the
corresponding CycleGroup maps fibrewise.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.FiberCycleFamily

/-- The underlying map of `Over.homMk φ` is flat when `φ` is flat. -/
instance instFlat_overHomMk {S X Y : Scheme.{u}} {pX : X ⟶ S} {pY : Y ⟶ S}
    (φ : X ⟶ Y) (hφ : φ ≫ pY = pX) [Flat φ] :
    Flat (Over.homMk φ hφ : Over.mk pX ⟶ Over.mk pY).left :=
  inferInstanceAs (Flat φ)

/-- The underlying map of `Over.homMk φ` has the same relative dimension as `φ`. -/
instance instRelativeDimension_overHomMk {S X Y : Scheme.{u}} {pX : X ⟶ S}
    {pY : Y ⟶ S} (φ : X ⟶ Y) (hφ : φ ≫ pY = pX) (e : ℕ)
    [RelativeDimension φ e] :
    RelativeDimension (Over.homMk φ hφ : Over.mk pX ⟶ Over.mk pY).left e :=
  inferInstanceAs (RelativeDimension φ e)

end AlgebraicGeometry.Scheme.Hom.FiberCycleFamily
