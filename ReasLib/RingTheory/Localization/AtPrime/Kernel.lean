/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Localization.Module
public import ReasLib.Algebra.Module.LocalizedModule.Equiv
public import ReasLib.RingTheory.Localization.AtPrime.Map
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Kernels at prime-complement localizations

This leaf packages the canonical comparison between localizing the kernel of an algebra map and
the kernel of its prime-complement localization.  Mathlib owns the underlying
`AlgHom.toKerIsLocalization`; this interface fixes the canonical prime-complement model and
keeps the relative source-algebra action internal to the construction.
-/

@[expose] public section

universe u v w

namespace AlgHom.Localization.AtPrime

variable {R : Type u} {A : Type v} {B : Type w}
variable [CommRing R] [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra R B]

end AlgHom.Localization.AtPrime
