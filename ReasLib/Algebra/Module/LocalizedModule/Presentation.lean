/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Localized Quotient Presentations

This leaf packages the quotient comparison attached to a presentation map.
When a relation submodule becomes the kernel after localization, a surjective
localized presentation induces a canonical equivalence from the localized
source quotient to the localized target.

@stack 05N6
-/

@[expose] public section

universe u v w

namespace Submodule

variable {R : Type u} [CommSemiring R]
variable {M : Type v} [AddCommMonoid M] [Module R M]
variable {N : Type w} [AddCommMonoid N] [Module R N]

end Submodule

namespace LinearMap

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {N : Type w} [AddCommGroup N] [Module R N]

/-- Tag `05N6`: a surjective localized presentation with a specified equality
between the localized relation submodule and its localized kernel induces a
canonical equivalence from the localized source quotient to the localized
target. -/
@[stacks 05N6 "localized quotient presentation equivalence"]
noncomputable def localizedQuotientEquiv
    (S : Submonoid R) (f : M →ₗ[R] N) (K : Submodule R M)
    (h_surjective : Function.Surjective (LocalizedModule.map S f))
    (h_localizedKer : K.localized S = LinearMap.ker (LocalizedModule.map S f)) :
    LocalizedModule S (M ⧸ K) ≃ₗ[Localization S] LocalizedModule S N :=
  (_root_.localizedQuotientEquiv S K).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ h_localizedKer ≪≫ₗ
    (LocalizedModule.map S f).quotKerEquivOfSurjective h_surjective

end LinearMap
