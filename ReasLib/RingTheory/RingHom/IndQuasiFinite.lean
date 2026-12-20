/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.CategoryTheory.MorphismProperty.Ind
public import Mathlib.RingTheory.RingHom.QuasiFinite
public import Mathlib.RingTheory.RingHomProperties
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Ind-quasi-finite ring maps

This module owns the categorical presentation of a commutative-ring map that
is a filtered colimit of quasi-finite maps.  The public predicate is stated
directly for a ring homomorphism; the universe lift required by the
categorical presentation is confined to `RingHom.IndQuasiFinite.Raw`.
-/

@[expose] public section

open CategoryTheory MorphismProperty

universe u v w

namespace CommRingCat

/-- The morphism property on `CommRingCat` consisting of quasi-finite ring
maps. -/
abbrev quasiFinite : MorphismProperty CommRingCat.{u} :=
  RingHom.toMorphismProperty RingHom.QuasiFinite

end CommRingCat

namespace RingHom

section

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A]

/-- The representation-level ind-quasi-finite predicate with an arbitrary
universe for its filtered presentation. -/
abbrev IndQuasiFinite.Raw (f : R →+* A) : Prop :=
  ind.{w, max u v, max u v + 1} CommRingCat.quasiFinite
    (CommRingCat.ofHom f.ulift.{v, u})

/-- A ring map is ind-quasi-finite when it is a filtered colimit of
quasi-finite ring maps.  The public owner fixes the endpoint universe;
arbitrary presentation sizes belong to `RingHom.IndQuasiFinite.Raw`. -/
abbrev IndQuasiFinite (f : R →+* A) : Prop :=
  IndQuasiFinite.Raw.{u, v, max u v} f

end

namespace IndQuasiFinite

section

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A]

end

end IndQuasiFinite

namespace IndQuasiFinite.Raw

section

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A]

end

end IndQuasiFinite.Raw

namespace IndQuasiFinite.Raw

section

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]

end

end IndQuasiFinite.Raw

end RingHom
