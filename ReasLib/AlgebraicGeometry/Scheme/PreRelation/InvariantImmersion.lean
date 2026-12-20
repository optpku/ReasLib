/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.CategoryTheory.Subobject.Basic
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.Invariant
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.EtaleEquivalenceRelation

/-!
# Invariant immersions for scheme pre-relations

An invariant locally closed subscheme is an immersion whose associated subobject is invariant
under the source and target maps of the relation.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.PreRelation

/-- The subobject of `U.left` represented by an immersion `ι : Z ⟶ U` over `S`. -/
def subobjectMk {S : Scheme.{u}} {U Z : Over S} (ι : Z ⟶ U)
    [AlgebraicGeometry.IsImmersion ι.left] : Subobject U.left :=
  Subobject.mk ι.left

/-- An invariant locally closed subscheme of `U` is an immersion into `U` whose subobject is
invariant under `P`. -/
structure InvariantImmersion {S : Scheme.{u}} {U : Over S} (P : PreRelation U) where
  /-- The scheme over `S` underlying the invariant subscheme. -/
  Z : Over S
  /-- The inclusion of the invariant subscheme into `U`. -/
  ι : Z ⟶ U
  /-- The inclusion is an immersion of schemes. -/
  isImmersion : AlgebraicGeometry.IsImmersion ι.left
  /-- The subscheme is invariant under the source and target maps of `P`. -/
  isInvariant : P.IsInvariant (@subobjectMk _ _ _ ι isImmersion)

attribute [instance] InvariantImmersion.isImmersion
attribute [instance 100] IsEtaleEquivalenceRelation.isEquivalenceRelation

namespace InvariantImmersion

variable {S : Scheme.{u}} {U : Over S} {P : PreRelation U}

/-- The invariant immersion determined by an immersion whose subobject is invariant. -/
def ofι {Z : Over S} (ι : Z ⟶ U) [immersion : AlgebraicGeometry.IsImmersion ι.left]
    (invariant : P.IsInvariant (subobjectMk ι)) : InvariantImmersion P where
  Z := Z
  ι := ι
  isImmersion := immersion
  isInvariant := invariant

/-- The subobject of `U.left` represented by an invariant immersion. -/
def subobject (Z' : InvariantImmersion P) : Subobject U.left :=
  subobjectMk Z'.ι

/-- Two invariant immersions are equivalent when they represent the same subscheme. -/
def subobjectSetoid (P : PreRelation U) : Setoid (InvariantImmersion P) where
  r first second := first.subobject = second.subobject
  iseqv := ⟨fun _ => rfl, fun equality => equality.symm,
    fun first second => first.trans second⟩

/-- Invariant locally closed subschemes, independent of their chosen immersion presentations. -/
def SubobjectClass (P : PreRelation U) := Quotient (subobjectSetoid P)

/-- The restriction of `P` to an invariant immersion. -/
def restrictedRelation (Z' : InvariantImmersion P) : PreRelation Z'.Z :=
  P.pullback Z'.ι

end InvariantImmersion

end AlgebraicGeometry.Scheme.PreRelation
