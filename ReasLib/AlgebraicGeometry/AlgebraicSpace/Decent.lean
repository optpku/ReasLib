/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact

/-!
# Decent algebraic spaces

An algebraic space is decent when every point is represented by a quasi-compact
monomorphism from the spectrum of a field.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- An algebraic space is decent if every point is represented by a quasi-compact
monomorphism from the spectrum of a field. -/
@[mk_iff]
class IsDecent {S : Scheme.{u}} (X : AlgebraicSpace S) : Prop where
  /-- Every point arises from a quasi-compact monomorphism `Spec(K) ⟶ X`. -/
  exists_quasiCompact_mono :
    ∀ x : Points X, ∃ p : FieldValuedPoint X,
      QuasiCompact p.hom ∧ Mono p.hom ∧ Points.mk p = x

namespace IsDecent

end IsDecent

end AlgebraicGeometry.AlgebraicSpace
