/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Subspace
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleLocal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.Reduced.Immersion

/-!
# Radicial morphisms of algebraic spaces

A morphism of algebraic spaces over a scheme is radicial when every field-valued
fibre, after reduction, is empty or the spectrum of a purely inseparable extension
of the source field. This is strictly stronger than universal injectivity.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The algebraic space over `S` represented by `Spec(L)`, structured over `S` by
`Spec.map (algebraMap K L) ≫ σ`. -/
abbrev specFieldExtension {S : Scheme.{u}} {K : Type u} [Field K]
    (σ : Spec (.of K) ⟶ S) (L : Type u) [Field L] [Algebra K L] :
    AlgebraicSpace S :=
  ofOver (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ σ))

/-- The morphism `Spec(L) ⟶ Spec(K)` of algebraic spaces over `S` induced by
`algebraMap K L`. -/
def specFieldExtensionHom {S : Scheme.{u}} {K : Type u} [Field K]
    (σ : Spec (.of K) ⟶ S) (L : Type u) [Field L] [Algebra K L] :
    specFieldExtension σ L ⟶ ofOver (Over.mk σ) :=
  ofOverHomMk (Spec.map (CommRingCat.ofHom (algebraMap K L))) rfl

/-- An algebraic space over `Spec(K)` is empty, or isomorphic over `Spec(K)` to
`Spec(L)` for a purely inseparable field extension `L / K`. -/
def isEmptyOrPurelyInseparableOver {S : Scheme.{u}} {K : Type u} [Field K]
    (σ : Spec (.of K) ⟶ S) {X : AlgebraicSpace S}
    (π : X ⟶ ofOver (Over.mk σ)) : Prop :=
  IsEmpty (Points X) ∨
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : IsPurelyInseparable K L)
      (e : X ≅ specFieldExtension σ L),
      e.hom ≫ specFieldExtensionHom σ L = π

namespace isEmptyOrPurelyInseparableOver

end isEmptyOrPurelyInseparableOver

namespace Radicial

end Radicial

end AlgebraicGeometry.AlgebraicSpace
