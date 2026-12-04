/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.Composition
public import ReasLib.AlgebraicGeometry.BivariantClass.FlatPullback
public import ReasLib.AlgebraicGeometry.BivariantClass.ProperPushforward
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.RankDecomposition
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Tensor
public import ReasLib.AlgebraicGeometry.ChowCohomology.FirstChern
public import ReasLib.AlgebraicGeometry.Correspondence.Category
public import ReasLib.AlgebraicGeometry.Correspondence.Chow
public import ReasLib.AlgebraicGeometry.Correspondence.Graph
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Dual
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Tensor
public import ReasLib.AlgebraicGeometry.Scheme.ProjectiveBundle.TautologicalKernel
public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# From the relative self-product to the product over a field

For a morphism `p : P ⟶ X` of schemes over a field `k`,
`relativeProductMap p` sends the fiber product `P ×_X P` to the product
`P ×_k P` by pairing the two pullback projections. This map places the
relative diagonal of a projective bundle in the product over the ground
field, the ambient space for Chow correspondences.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Correspondence
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry BigOperators MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.ChowGroup.ProjectiveBundle

variable {k : Type u} [Field k]

/-- The canonical map from the relative self-product of `P` over `X` to the product
of `P` with itself over the ground field. -/
def relativeProductMap {X P : SchemeOverField k} (p : P ⟶ X) :
    pullback p p ⟶ P ⨯ P :=
  prod.lift (pullback.fst p p) (pullback.snd p p)

end AlgebraicGeometry.ChowGroup.ProjectiveBundle
