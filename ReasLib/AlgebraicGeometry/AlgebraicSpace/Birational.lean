/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Birational.Birational
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RationalMap.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison

/-!
# Birational algebraic spaces

A partial isomorphism of algebraic spaces is an isomorphism of dense open
subspaces over the base. Two algebraic spaces over `S` are birational when
such a partial isomorphism exists.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

/-- A partial isomorphism from `X` to `Y` is an isomorphism between dense open
subspaces of `X` and `Y` over `S`. -/
structure PartialIso (X Y : AlgebraicSpace S) where
  /-- The source open subspace of a partial isomorphism. -/
  source : smallZariskiSite X
  /-- The source open subspace is dense in `X`. -/
  dense_source : IsDense source.hom
  /-- The target open subspace of a partial isomorphism. -/
  target : smallZariskiSite Y
  /-- The target open subspace is dense in `Y`. -/
  dense_target : IsDense target.hom
  /-- The underlying isomorphism of open subspaces over `S`. -/
  iso : source.left ≅ target.left

namespace PartialIso

/-- The inverse of a partial isomorphism. -/
def symm {X Y : AlgebraicSpace S} (f : PartialIso X Y) : PartialIso Y X where
  source := f.target
  dense_source := f.dense_target
  target := f.source
  dense_target := f.dense_source
  iso := f.iso.symm

end PartialIso

/-- Algebraic spaces `X` and `Y` over `S` are birational if there exists a partial
isomorphism between them. -/
def Birational (X Y : AlgebraicSpace S) : Prop :=
  Nonempty (PartialIso X Y)

namespace Birational

end Birational

end AlgebraicGeometry.AlgebraicSpace
