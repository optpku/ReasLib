/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.SetTheory.Cardinal.ENat

set_option backward.isDefEq.respectTransparency false

/-!
# Residue fields of scheme morphisms

This leaf provides the canonical algebra structure on the residue fields
induced by a morphism of schemes.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- A scheme morphism induces the canonical algebra structure
`κ(f(x)) → κ(x)` on residue fields. -/
noncomputable instance residueFieldAlgebra {X S : Scheme.{u}} (f : X ⟶ S) (x : X) :
    Algebra (S.residueField (f x)) (X.residueField x) :=
  (f.residueFieldMap x).hom.toAlgebra

/-- The transcendence degree of the residue field extension, including infinite degree. -/
noncomputable abbrev residueFieldTranscendenceDegreeAt {X S : Scheme.{u}}
    (f : X ⟶ S) (x : X) : ℕ∞ :=
  Cardinal.toENat (Algebra.trdeg (S.residueField (f x)) (X.residueField x))

/-- The natural-number projection of the residue-field transcendence degree.
This projection sends infinite degree to zero; finite-degree geometric interfaces
must establish finiteness before using it. -/
noncomputable abbrev residueFieldTrdegAt {X S : Scheme.{u}} (f : X ⟶ S) (x : X) : ℕ :=
  Cardinal.toNat (Algebra.trdeg (S.residueField (f x)) (X.residueField x))

namespace ResidueField

/-- A morphism `f : X ⟶ Spec k` induces the canonical `k`-algebra structure on the residue
field of every point of `X`. -/
@[stacks 0C52]
noncomputable abbrev algebraOfSpec
    {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) (x : X) :
    Algebra k (X.residueField x) :=
  (((f.residueFieldMap x).hom).comp
      (((Scheme.Spec.residueFieldIso (CommRingCat.of k) (f x)).inv).hom.comp
        (algebraMap k (f x).asIdeal.ResidueField))).toAlgebra

/-- The ring map underlying `algebraOfSpec`.  This is the canonical map
`k →+* κ(x)` attached to a point of a scheme over `Spec k`; downstream statements can use it
without introducing a local algebra instance merely to expose `algebraMap k κ(x)`. -/
noncomputable abbrev mapOfSpec
    {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) (x : X) :
    k →+* X.residueField x :=
  @algebraMap k (X.residueField x) _ _ (algebraOfSpec f x)

end ResidueField

end AlgebraicGeometry.Scheme.Hom
