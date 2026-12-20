/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Topology.Connected.TotallyDisconnected
public import ReasLib.Algebra.WLocalHull.WLocalization
public import ReasLib.RingTheory.Localization.Specializing
public import ReasLib.Topology.WLocal
public import ReasLib.RingTheory.RingHom.IndZariski

/-!
# Specializing localization of the w-localization along a closed stratum

The ring obtained by first forming the w-localization `A_w` and then
specializing along `V(I A_w)`.
-/

@[expose] public section

universe u

namespace Algebra.WLocalHull

variable (A : Type u) [CommRing A] (I : Ideal A)

/-- The ring obtained by w-localizing `A` and then specializing along the closed
stratum `V(I A_w)`. -/
abbrev alongClosed : Type u :=
  Localization.specializing (1 : wLocalization A) (I.map (algebraMap A (wLocalization A)))

end Algebra.WLocalHull
