/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.VersalAt
public import ReasLib.AlgebraicGeometry.Scheme.Artinian.Local
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Basic.Coherence
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.CatCommSqOver
public import ReasLib.AlgebraicGeometry.FormalDeformation.Predeformation.ResidueExtension
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ResidueField.Extension

/-!
# Predeformation functor after a finite residue-field extension

A finite extension `l / κ(u0)` determines the morphism `u_{l,0} : Spec(l) ⟶ U`,
the slice object of `(Sch/U)_fppf` over `Spec(l)`, the restriction `x_{l,0}` of
an object `x` over `U`, and the induced morphism of predeformation categories
`ℱ_{(Sch/U)_fppf, l, u_{l,0}} ⟶ ℱ_{X, l, x_{l,0}}`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor
open scoped BasedFunctor

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

/-- The morphism `u_{l,0} : Spec(l) ⟶ U` associated to a residue-field extension
`l / κ(u0)`. -/
def fromResidueExtension {U : Scheme.{u}} (u0 : U) (l : Type u) [Field l]
    [Algebra (residueFieldType u0) l] :
    Spec (CommRingCat.of l) ⟶ U :=
  Scheme.AffineBaseChange.specMap (residueFieldType u0) l ≫ fromResidueField u0

end AlgebraicGeometry.GroupoidsOver
