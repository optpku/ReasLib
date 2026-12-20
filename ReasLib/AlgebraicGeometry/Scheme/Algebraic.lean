/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicGeometry.Over
public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType

/-!
# Algebraic schemes over a field

This leaf owns the standard finite-type and locally-finite-type predicates for
schemes equipped with a structure morphism to the spectrum of a field.
-/

@[expose] public section

open scoped AlgebraicGeometry
open CategoryTheory

universe u

namespace AlgebraicGeometry

section

variable {k : Type u} [Field k]

/-- A scheme over the field `k` is algebraic if its structure morphism to
`Spec (CommRingCat.of k)` is of finite type. -/
@[stacks 06LG]
abbrev Algebraic (X : Over (Spec (CommRingCat.of k))) : Prop :=
  Scheme.Hom.FiniteType X.hom

/-- A scheme of finite type over a field is Noetherian. -/
instance Algebraic.isNoetherian (X : Over (Spec (CommRingCat.of k))) [Algebraic X] :
    IsNoetherian X.left where
  toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian X.hom
  toCompactSpace := QuasiCompact.compactSpace_of_compactSpace X.hom

/-- A scheme over the field `k` is locally algebraic if its structure morphism to
`Spec (CommRingCat.of k)` is locally of finite type. -/
@[stacks 06LG]
abbrev LocallyAlgebraic (X : Over (Spec (CommRingCat.of k))) : Prop :=
  LocallyOfFiniteType X.hom

end

end AlgebraicGeometry
