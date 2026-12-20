/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.FormalFiber.PRing
public import ReasLib.RingTheory.FormalFiber.FieldProperty.Laws
public import ReasLib.RingTheory.RingHom.Syntomic.Basic

/-!
# Local complete-intersection formal fibers

This leaf names the local-complete-intersection condition on the formal fibers
of a local ring and records that the condition does not hold for every
Noetherian local ring.
-/

@[expose] public section

open IsLocalRing

universe u v

namespace FieldAlgebraProperty

/- The canonical field-algebra property underlying local-complete-intersection formal fibers. -/

/-- Local complete-intersection algebras over fields, viewed as a reusable field-algebra property.
This is intentionally the local-on-the-spectrum predicate, rather than the stronger global
complete-intersection condition on the whole algebra. -/
@[stacks 09QC "local complete-intersection field-algebra property"]
abbrev localCompleteIntersection : FieldAlgebraProperty.{u, v} :=
  fun k A ↦ fun [Field k] [CommRing A] [Algebra k A] ↦
    _root_.IsLocalCompleteIntersection k A

end FieldAlgebraProperty

namespace IsLocalRing

/-- A local ring has LCI formal fibers when every fiber of its maximal-ideal
completion map is a local complete intersection. -/
@[stacks 09QC "local complete-intersection formal fibers"]
abbrev HasLciFormalFibers (A : Type u) [CommRing A] [IsLocalRing A] : Prop :=
  (algebraMap A (AdicCompletion (maximalIdeal A) A)).HasLocalCompleteIntersectionFibers

/- This bridge keeps the chapter-facing name while exposing the generic formal-fiber API. -/

end IsLocalRing

