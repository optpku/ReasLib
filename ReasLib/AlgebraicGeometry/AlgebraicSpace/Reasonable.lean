/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiberDegree

/-!
# Reasonable algebraic spaces

An algebraic space is reasonable when every étale morphism from an affine scheme
has universally bounded fibres.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MorphismProperty

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- An algebraic space is reasonable if every étale morphism from an affine scheme has
universally bounded fibres. -/
@[mk_iff]
class IsReasonable {S : Scheme.{u}} (X : AlgebraicSpace S) : Prop where
  /-- Affine étale morphisms from schemes into `X` have universally bounded fibres. -/
  affine_etale_universallyBounded {U : Over S} (φ : ofOver U ⟶ X) [IsAffine U.left]
      [Etale φ] : universallyBoundedFibres φ

namespace IsReasonable

end IsReasonable

end AlgebraicGeometry.AlgebraicSpace
