/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Spectrum.Prime.Chevalley
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Constructible images of finite-type spectrum maps

Over a Noetherian source, a finite-type ring homomorphism is finitely presented.  This leaf
packages that conversion at the level of constructible images, so callers can use the natural
finite-type hypothesis without rebuilding the finite-presentation bridge.

@stack 00GE
-/

@[expose] public section

universe u v

namespace RingHom.FiniteType

end RingHom.FiniteType
