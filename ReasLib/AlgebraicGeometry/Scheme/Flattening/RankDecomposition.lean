/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import ReasLib.AlgebraicGeometry.Scheme.BaseChange.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FlatOver
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Fpqc
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat
public import Mathlib.AlgebraicGeometry.Fiber
public import ReasLib.AlgebraicGeometry.Scheme.Etale.Neighborhood
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.ClosedPoint
public import ReasLib.Topology.Specialization.Dimension
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDimension.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Flattening.FreeAtGenericPoints
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeDimension
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Finite rank decomposition of the flat-in-dimensions functor

The coproduct is described by clopen rank partitions of each test scheme. In particular, a
section may have different ranks on different clopen pieces, and the empty test scheme has
one section. A pointwise coproduct of the underlying presheaves does not have this behaviour.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Flattening

variable {X S : Scheme.{u}} (f : X ⟶ S) (ℱ : X.Modules)

/-- The clopen piece on which the rank label is `p`, viewed as an open subscheme of `T`. -/
def rankPartitionOpen {c : ℕ} (T : Over S)
    (r : LocallyConstant T.left (Fin (c + 1))) (p : Fin (c + 1)) : T.left.Opens :=
  ⟨r ⁻¹' {p}, r.isLocallyConstant {p}⟩

section RankPartitions

variable [Smooth f] [GeometricallyIrreducible f] [ℱ.IsQuasicoherent] [ℱ.IsFiniteType]

/-- A rank partition carries the actual generic-point rank condition on each clopen piece.
The structural map of the `p`-piece is its open immersion followed by `T.hom`. -/
def IsGenericRankPartition {c : ℕ} (T : Over S)
    (r : LocallyConstant T.left (Fin (c + 1))) : Prop :=
  ∀ p : Fin (c + 1), IsFreeAtGenericPoints f ℱ p
    (Over.mk ((rankPartitionOpen T r p).ι ≫ T.hom))

variable (d : ℕ) [Scheme.Hom.RelativeDimension f d]

end RankPartitions

variable (d : ℕ)
variable [IsAffine X] [IsAffine S] [Smooth f] [GeometricallyIrreducible f]
  [Scheme.Hom.RelativeDimension f d] [ℱ.IsFinitePresentation]

end AlgebraicGeometry.Scheme.Flattening
