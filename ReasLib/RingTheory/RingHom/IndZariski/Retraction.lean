/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.ExtremallyDisconnected
public import ReasLib.RingTheory.RingHom.Local.Properties
public import ReasLib.Topology.WLocal
public import ReasLib.RingTheory.RingHom.IndZariski
import Mathlib.Tactic.CrossRefAttribute

/-!
# Retractions of faithfully flat ind-Zariski ring maps

A commutative ring has retractions for every faithfully flat identifying-local-rings
map if and only if it has retractions for every faithfully flat ind-Zariski map, if
and only if its spectrum is w-local with extremally disconnected connected
components.
-/

@[expose] public section

universe u

namespace Algebra

/-- A commutative ring has the faithfully flat identifying-local-rings retraction
property when every faithfully flat ring map out of it that identifies local rings
admits a ring-homomorphism retraction. -/
def HasFaithfullyFlatIsIsoOnLocalRingsRetraction (A : Type u) [CommRing A] : Prop :=
  ∀ (B : Type u) [CommRing B] (f : A →+* B),
    f.FaithfullyFlat → f.IsIsoOnLocalRings →
      ∃ r : B →+* A, r.comp f = RingHom.id A

/-- A commutative ring has the faithfully flat ind-Zariski retraction property when
every faithfully flat ind-Zariski ring map out of it admits a ring-homomorphism
retraction. -/
def HasFaithfullyFlatIndZariskiRetraction (A : Type u) [CommRing A] : Prop :=
  ∀ (B : Type u) [CommRing B] (f : A →+* B),
    f.FaithfullyFlat → f.IndZariski →
      ∃ r : B →+* A, r.comp f = RingHom.id A

namespace HasFaithfullyFlatIsIsoOnLocalRingsRetraction

end HasFaithfullyFlatIsIsoOnLocalRingsRetraction

namespace HasFaithfullyFlatIndZariskiRetraction

end HasFaithfullyFlatIndZariskiRetraction

end Algebra

namespace RingHom.IndZariski

end RingHom.IndZariski
