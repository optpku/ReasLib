/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.RingTheory.GradedAlgebra.HomogeneousLocalization.Module.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Degree-zero parts away from one homogeneous element

This leaf provides the powers-of-one-element presentation of the generic degree-zero homogeneous
localized module construction.
-/

@[expose] public section

noncomputable section

universe u v w z

namespace HomogeneousLocalization.Away.Module

variable {ι : Type u} [AddCommMonoid ι] [DecidableEq ι]
variable {S : Type v} [CommRing S]
variable {σ : Type w} [SetLike σ S] [AddSubgroupClass σ S]
variable {M : Type z} [AddCommMonoid M] [Module S M]
variable {τ : Type*} [SetLike τ M] [AddSubmonoidClass τ M]
variable (𝒜 : ι → σ) (ℳ : ι → τ)
variable [GradedRing 𝒜] [SetLike.GradedSMul 𝒜 ℳ]

/-- The standard fraction `m / f^n` in the ordinary localization away from `f`. -/
@[stacks 07Z2 "homogeneous localized module standard fraction"]
noncomputable abbrev powMk {d : ι} (f : 𝒜 d) (n : ℕ) (m : M) :
    LocalizedModule.Away (f : S) M :=
  LocalizedModule.mk m ⟨(f : S) ^ n, pow_mem (Submonoid.mem_powers (f : S)) n⟩

/-- The well-typed standard fraction whose numerator has the degree required for a degree-zero
away fraction.  The raw `powMk` remains available for calculations on arbitrary numerators. -/
@[stacks 07Z2 "homogeneous standard fraction with typed numerator"]
noncomputable abbrev powMkHomogeneous {d : ι} (f : 𝒜 d) (n : ℕ) (m : ℳ (n • d)) :
    LocalizedModule.Away (f : S) M :=
  powMk 𝒜 f n (m : M)

end HomogeneousLocalization.Away.Module
