/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import ReasLib.FieldTheory.Galois.IntegralClosure.FixedPoints
public import ReasLib.RingTheory.Ideal.Inertia
public import ReasLib.RingTheory.Invariant.FixedPoints.Etale
public import ReasLib.RingTheory.RingHom.IndEtale.Colimit

/-!
# Integral closures and ind-étale ring maps

This module re-exports fixed subalgebras of integral closures and the ring-theoretic
tools used to study them locally, including localization at prime ideals, inertia
groups and étale loci. It also exposes the filtered-colimit theory of ind-étale
ring maps.
-/

@[expose] public section

universe u v w

namespace integralClosure.FixedPoints

end integralClosure.FixedPoints
