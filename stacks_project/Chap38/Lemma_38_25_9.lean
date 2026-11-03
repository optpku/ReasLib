/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.PureSpreadout.Fiberwise
import StacksCheckRecall

@[expose] public section

universe u v w x z

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
variable (S : Submonoid B) {N : Type w} [AddCommGroup N]
variable [Module (Localization S) N] [Module B N] [Module A N]
variable [IsScalarTower B (Localization S) N] [IsScalarTower A B N]
variable [Module.FinitePresentation (Localization S) N]
variable {M : Type x} [AddCommGroup M] [Module A M]

/- Lemma 38.25.9: in the setup of 38.25.6.1, if `N` and `M` are flat over
`A` and an `A`-linear map `u : N →ₗ[A] M` is injective on every residue-field
fiber, then `u` is universally injective over `A`. -/

