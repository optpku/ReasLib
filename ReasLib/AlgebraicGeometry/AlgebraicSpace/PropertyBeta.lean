/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points

/-!
# Property (β) for algebraic spaces

An algebraic space has property (β) when each point is represented by a monomorphism
from the spectrum of a field.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MorphismProperty

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- An algebraic space has property (β) if every point is represented by a monomorphism from
the spectrum of a field. -/
@[mk_iff]
class HasPropertyBeta {S : Scheme.{u}} (X : AlgebraicSpace S) : Prop where
  /-- Every point arises from a monomorphism `Spec(K) ⟶ X`. -/
  exists_mono :
    ∀ x : Points X, ∃ p : FieldValuedPoint X, Mono p.hom ∧ Points.mk p = x

namespace HasPropertyBeta

end HasPropertyBeta

end AlgebraicGeometry.AlgebraicSpace
