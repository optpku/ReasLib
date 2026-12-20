/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.ExtremallyDisconnected
public import ReasLib.RingTheory.Etale.WContractible
public import ReasLib.RingTheory.Etale.Retraction
public import ReasLib.RingTheory.Henselian.StrictHenselian
public import ReasLib.RingTheory.RingHom.IndEtale.Basic
public import ReasLib.RingTheory.RingHom.IndZariski.Retraction
import Mathlib.Tactic.CrossRefAttribute

/-!
# W-contractible characterizations

A commutative ring is w-contractible if and only if every faithfully flat
ind-étale ring map out of it has a retraction, if and only if its spectrum is
w-local with extremally disconnected connected components and strictly henselian
localizations at maximal ideals.
-/

@[expose] public section

universe u

namespace Algebra

/-- A commutative ring has the faithfully flat ind-étale retraction property
when every faithfully flat ind-étale ring map out of it admits a
ring-homomorphism retraction. -/
def HasFaithfullyFlatIndEtaleRetraction (A : Type u) [CommRing A] : Prop :=
  ∀ (B : Type u) [CommRing B] (f : A →+* B),
    f.FaithfullyFlat → f.IndEtale →
      ∃ r : B →+* A, r.comp f = RingHom.id A

namespace HasFaithfullyFlatIndEtaleRetraction

end HasFaithfullyFlatIndEtaleRetraction

end Algebra

namespace IsWContractibleRing

end IsWContractibleRing
