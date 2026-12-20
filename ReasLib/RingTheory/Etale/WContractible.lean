/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.RingHom.WeaklyEtale

/-!
# W-contractible rings

A commutative ring is w-contractible when every faithfully flat weakly étale
ring map out of it admits a retraction.
-/

@[expose] public section

universe u v

/-- A commutative ring is w-contractible when every faithfully flat weakly étale
ring map out of it admits a retraction. -/
@[mk_iff, stacks 0981]
class IsWContractibleRing (A : Type u) [CommRing A] : Prop where
  /-- Every faithfully flat weakly étale ring map out of `A` has a retraction. -/
  exists_retraction {B : Type v} [CommRing B] (f : A →+* B)
      (hf : f.FaithfullyFlat) (hwe : f.WeaklyEtale) :
    ∃ r : B →+* A, r.comp f = RingHom.id A

namespace IsWContractibleRing

end IsWContractibleRing
