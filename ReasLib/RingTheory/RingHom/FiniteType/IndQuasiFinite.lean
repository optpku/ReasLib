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
public import Mathlib.RingTheory.RingHomProperties
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.RingHom.FiniteType.QuasiFinite
public import ReasLib.RingTheory.RingHom.IndQuasiFinite

/-!
# Finite-type ind-quasi-finite ring maps

Mathlib's `RingHom.IndQuasiFinite` is built from its finite-fibre predicate.
This module defines the stronger filtered-colimit condition in which every
stage is also of finite type, together with its bridge to the underlying
ind-quasi-finite predicate.
-/

@[expose] public section

open CategoryTheory MorphismProperty

universe u v w

namespace CommRingCat

/-- The morphism property consisting of finite-type quasi-finite ring maps. -/
abbrev finiteTypeQuasiFinite : MorphismProperty CommRingCat.{u} :=
  RingHom.toMorphismProperty RingHom.FiniteType.QuasiFinite

end CommRingCat

namespace RingHom.FiniteType

section

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A]

/-- The representation-level finite-type ind-quasi-finite predicate with an
arbitrary universe for its filtered presentation. -/
abbrev IndQuasiFinite.Raw (f : R →+* A) : Prop :=
  ind.{w, max u v, max u v + 1} CommRingCat.finiteTypeQuasiFinite
    (CommRingCat.ofHom f.ulift.{v, u})

/-- A ring map is finite-type ind-quasi-finite when it is a filtered colimit
of finite-type quasi-finite ring maps.  The public owner fixes the endpoint
universe; arbitrary presentation sizes belong to
`RingHom.FiniteType.IndQuasiFinite.Raw`. -/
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

end RingHom.FiniteType
