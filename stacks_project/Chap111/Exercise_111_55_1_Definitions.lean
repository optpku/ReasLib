/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Noetherian.Ideal
public import ReasLib.AlgebraicGeometry.Scheme.Noetherian.Characterization
public import ReasLib.RingTheory.RingHom.Finite.Generators
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Finite.Cover
public import ReasLib.RingTheory.KrullDimension.Chains
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry BigOperators

universe u v

variable {R A : Type u} {B : Type v} [CommRing R] [CommRing A] [CommRing B]
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (φ : A →+* B)

/- Exercise 111.55.1 (Definitions) (1): a Noetherian ring. -/

#check (IsNoetherianRing R : Prop)

#check (isNoetherianRing_iff_ideal_fg R :
  IsNoetherianRing R ↔ ∀ I : Ideal R, I.FG)

/- Exercise 111.55.1 (Definitions) (2): a Noetherian scheme. -/

#check (IsNoetherian X : Prop)

#check (isNoetherian_iff (X := X) :
  IsNoetherian X ↔ IsLocallyNoetherian X ∧ CompactSpace X)

/- Exercise 111.55.1 (Definitions) (3): a finite ring homomorphism. -/

#check (φ.Finite : Prop)

#check (RingHom.finite_algebraMap :
  ∀ {A : Type u} {B : Type u} [CommRing A] [CommRing B] [Algebra A B],
    (algebraMap A B).Finite ↔ Module.Finite A B)

/- Exercise 111.55.1 (Definitions) (4): a finite morphism of schemes. -/

#check (IsFinite f : Prop)

#check (isFinite_iff f :
  IsFinite f ↔
    IsAffineHom f ∧
      ∀ U : Y.Opens, IsAffineOpen U → (f.app U).hom.Finite)

/- Exercise 111.55.1 (Definitions) (5): the dimension of a ring. -/

#check (ringKrullDim R : WithBot ℕ∞)
