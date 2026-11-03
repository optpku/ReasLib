/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleLocal
public import ReasLib.AlgebraicGeometry.Scheme.Jacobson.Etale

/-!
# Jacobson algebraic spaces

An algebraic space is Jacobson when it admits a representable étale locally-surjective
atlas from a Jacobson scheme, equivalently when every étale morphism from a scheme has
Jacobson source.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- An algebraic space is Jacobson if it admits a representable étale locally-surjective
atlas whose source is a Jacobson scheme. -/
@[mk_iff]
class IsJacobson {S : Scheme.{u}} (X : AlgebraicSpace S) : Prop where
  /-- There is a representable étale locally-surjective atlas from a Jacobson scheme. -/
  exists_jacobson_etaleCover :
    existsSurjectiveEtale (fun U : Scheme.{u} ↦ JacobsonSpace U) X

namespace IsJacobson

/-- A Jacobson algebraic space admits a representable étale locally-surjective atlas from a
Jacobson scheme. -/
theorem spec {S : Scheme.{u}} (X : AlgebraicSpace S) [IsJacobson X] :
    existsSurjectiveEtale (fun U : Scheme.{u} ↦ JacobsonSpace U) X :=
  exists_jacobson_etaleCover (X := X)

/-- A representable étale locally-surjective atlas from a Jacobson scheme witnesses that the
algebraic space is Jacobson. -/
theorem of {S : Scheme.{u}} {X : AlgebraicSpace S}
    (h : existsSurjectiveEtale (fun U : Scheme.{u} ↦ JacobsonSpace U) X) :
    IsJacobson X :=
  ⟨h⟩

end IsJacobson

end AlgebraicGeometry.AlgebraicSpace
