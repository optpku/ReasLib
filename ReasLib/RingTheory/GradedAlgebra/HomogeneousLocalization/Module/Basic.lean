/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.GradedMulAction
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Degree-zero parts of homogeneous localized modules

This leaf owns the degree-zero module construction for an arbitrary submonoid of denominators.
Specializations such as localization away from one homogeneous element belong in thin companion
leaves.
-/

@[expose] public section

noncomputable section

universe u v w z

namespace HomogeneousLocalization.Module

variable {ι : Type u} [AddCommMonoid ι] [DecidableEq ι]
variable {S : Type v} [CommRing S]
variable {σ : Type w} [SetLike σ S] [AddSubgroupClass σ S]
variable (𝒜 : ι → σ) [GradedRing 𝒜]
variable {M : Type z} [AddCommMonoid M] [Module S M]
variable {τ : Type*} [SetLike τ M] [AddSubmonoidClass τ M]

/-- The ordinary localized module is canonically a module over the homogeneous localization at
the same denominator submonoid. -/
@[stacks 00JR "localized module over a homogeneous localization"]
noncomputable instance instLocalizedModule (P : Submonoid S) :
    Module (HomogeneousLocalization 𝒜 P) (LocalizedModule P M) :=
  Module.compHom (LocalizedModule P M)
    (algebraMap (HomogeneousLocalization 𝒜 P) (Localization P))

/-- The carrier of the degree-zero homogeneous localization of a graded module. -/
@[stacks 00JR "degree-zero homogeneous localized module carrier"]
def degreeZeroPartSet (ℳ : ι → τ) [SetLike.GradedSMul 𝒜 ℳ]
    (P : Submonoid S) : Set (LocalizedModule P M) :=
  { z | ∃ i, ∃ m : ℳ i, ∃ s : 𝒜 i, ∃ hs : (s : S) ∈ P,
    z = LocalizedModule.mk (m : M) ⟨(s : S), hs⟩ }

end HomogeneousLocalization.Module
