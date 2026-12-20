/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import ReasLib.AlgebraicGeometry.AlgebraicCycle.Fundamental
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Graph
public import ReasLib.AlgebraicGeometry.AlgebraicCycle.Support
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Basic
public import ReasLib.Topology.KrullDimension.Equidimensional
public import ReasLib.Topology.KrullDimension.PureCodimension

/-!
# Degree-zero correspondences by support codimension

For a cycle on the fiber product of two schemes over a field,
`IsDegreeZeroCorrespondence` tests its geometric support over a family of
opens of the first factor indexed by natural numbers. For each index `d`,
the support intersected with the inverse image of the corresponding open
under the first projection must have pure codimension `d` in the product.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicCycle

/-- A cycle on `X ×ₖ Y` is a degree-zero correspondence when its geometric support has pure
codimension `d` over every clopen equidimensional stratum `Xd d` of `X`. -/
def IsDegreeZeroCorrespondence
    {k : Type u} [Field k] {X Y : SchemeOverField k}
    (Xd : ℕ → X.left.Opens)
    (α : AlgebraicCycle (pullback X.hom Y.hom) ℤ) : Prop :=
  ∀ d, HasPureCodimension
    (geometricSupport α ∩
      (pullback.fst X.hom Y.hom).base ⁻¹' (Xd d : Set X.left)) d

end AlgebraicGeometry.AlgebraicCycle
