/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.CategoryTheory.MorphismProperty.Ind
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.RingHomProperties
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Ind-etale ring homomorphisms

This module owns the categorical presentation of an ind-etale commutative-ring
homomorphism.  The public predicate is phrased for an arbitrary ring map; the
`ULift` bookkeeping required by the categorical owner remains implementation
detail.
-/

open CategoryTheory MorphismProperty RingHom

universe u v w

namespace CommRingCat

/-- The morphism property on `CommRingCat` consisting of etale ring maps. -/
abbrev etale : MorphismProperty CommRingCat.{u} :=
  fun _ _ f => f.hom.Etale

end CommRingCat

namespace RingHom

section

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A]

/-- The representation-level ind-etale predicate with an arbitrary universe
for the filtered presentation. -/
abbrev IndEtale.Raw (f : R →+* A) : Prop :=
  ind.{w, max u v, max u v + 1} CommRingCat.etale
    (CommRingCat.ofHom f.ulift.{v, u})

/-- A ring map is ind-etale when it is a filtered colimit of etale algebras.
The public owner uses the canonical endpoint universe; arbitrary presentation
sizes belong to `IndEtale.Raw`. -/
@[stacks 097I "ind-etale ring maps"]
abbrev IndEtale (f : R →+* A) : Prop :=
  IndEtale.Raw.{u, v, max u v} f

end

namespace IndEtale

section

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A]

end

end IndEtale

namespace IndEtale.Raw

section

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A]

end

end IndEtale.Raw

namespace IndEtale.Raw

section

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]

end

end IndEtale.Raw

end RingHom
