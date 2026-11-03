/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.KrullDimension.Zero
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Localization.Map
public import ReasLib.RingTheory.Smooth.Factorization.SmoothAt
public import ReasLib.RingTheory.Smooth.Resolution.AtPrime

@[expose] public section

/-!
# Descending resolutions from a prime localization

The localized algebra homomorphism is the canonical
`AlgHom.localizeBaseAt`; no theorem-local algebra structures are needed.
-/

universe u v w

namespace AlgHom

variable {R : Type u} {A : Type v} {Λ : Type w}
variable [CommRing R] [CommRing A] [CommRing Λ]
variable [Algebra R A] [Algebra R Λ]

namespace Factorisation.Finite.SmoothAt

end Factorisation.Finite.SmoothAt

namespace ResolvableAtPrime

namespace Localization

end Localization

end ResolvableAtPrime

end AlgHom
