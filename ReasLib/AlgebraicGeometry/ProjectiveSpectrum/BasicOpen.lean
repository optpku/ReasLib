/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.RingTheory.GradedAlgebra.Radical
public import ReasLib.Algebra.Module.LocalizedModule.Away.Map
public import ReasLib.RingTheory.GradedAlgebra.HomogeneousLocalization.Away.Module
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.StandardOpenCover

/-!
# Comparisons between basic-open charts of projective spectra

An inclusion between basic opens defined by positive-degree homogeneous elements induces
canonical comparison maps on ordinary and degree-zero localizations. This module also records
the corresponding localization equivalences, module maps, geometric compatibility, and finite
standard-open refinements.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry
open HomogeneousLocalization

noncomputable section

universe u v w z

namespace AlgebraicGeometry

section

variable {A : Type u} {σ : Type v}
variable [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]
variable {f g : A} {m n : ℕ}

/-- An inclusion `D₊(g) ⊆ D₊(f)` makes the image of `f` invertible in the ordinary
localization away from `g`. -/
theorem isUnit_localizationAway_of_basicOpen_le (hf : f ∈ 𝒜 m) (hm : 0 < m)
    (hg : g ∈ 𝒜 n) (hn : 0 < n)
    (hgf : Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 f) :
    IsUnit (algebraMap A (Localization.Away g) f) := by
  apply (PrimeSpectrum.basicOpen_le_basicOpen_iff_algebraMap_isUnit
    (f := g) (g := f) (S := Localization.Away g)).mp
  intro p hp
  change g ∉ p.asIdeal at hp
  change f ∉ p.asIdeal
  intro hfp
  let q : ProjectiveSpectrum 𝒜 :=
    { asHomogeneousIdeal := p.asIdeal.homogeneousCore 𝒜
      isPrime := p.isPrime.homogeneousCore
      not_irrelevant_le := by
        intro h
        exact hp (Ideal.toIdeal_homogeneousCore_le 𝒜 p.asIdeal
          (h (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hn hg))) }
  have hgq : q ∈ Proj.basicOpen 𝒜 g := by
    intro h
    exact hp (Ideal.toIdeal_homogeneousCore_le 𝒜 p.asIdeal h)
  exact (hgf hgq) (Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨m, hf⟩ hfp)

/-- The canonical algebra map from the localization away from `f` to the localization away
from `g`, associated to an inclusion `D₊(g) ⊆ D₊(f)`. -/
noncomputable def localizationAwayToAwayAlgHom
    (hf : f ∈ 𝒜 m) (hm : 0 < m) (hg : g ∈ 𝒜 n) (hn : 0 < n)
    (hgf : Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 f) :
    Localization.Away f →ₐ[A] Localization.Away g :=
  IsLocalization.Away.liftAlgHom
    (A := A) (S := Localization.Away f) (P := Localization.Away g)
    (f := Algebra.ofId A (Localization.Away g)) f
    (isUnit_localizationAway_of_basicOpen_le 𝒜 hf hm hg hn hgf)

/-- The ring-hom view of the canonical comparison between two ordinary localizations. -/
noncomputable def localizationAwayToAwayRingHom
    (hf : f ∈ 𝒜 m) (hm : 0 < m) (hg : g ∈ 𝒜 n) (hn : 0 < n)
    (hgf : Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 f) :
    Localization.Away f →+* Localization.Away g :=
  (localizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf).toRingHom

section DegreeZeroModule

variable {M : Type w} [AddCommGroup M] [Module A M]
variable {τ : Type z} [SetLike τ M] [AddSubmonoidClass τ M]
variable (ℳ : ℕ → τ) [SetLike.GradedSMul 𝒜 ℳ]

/-- Extract a power-denominator representative directly from the carrier, independently of the
proof fields making that carrier a submodule. -/
private theorem exists_powMkHomogeneous_of_mem_degreeZeroPartSet
    (hg : g ∈ 𝒜 n) {x : LocalizedModule.Away g M}
    (hx : x ∈ HomogeneousLocalization.Module.degreeZeroPartSet 𝒜 ℳ (Submonoid.powers g)) :
    ∃ k, ∃ a : ℳ (k • n),
      x = HomogeneousLocalization.Away.Module.powMkHomogeneous 𝒜 ℳ ⟨g, hg⟩ k a := by
  change ∃ i, ∃ a : ℳ i, ∃ s : 𝒜 i, ∃ hs : (s : A) ∈ Submonoid.powers g,
    x = LocalizedModule.mk (a : M) ⟨(s : A), hs⟩ at hx
  rcases hx with ⟨i, a, s, hs, rfl⟩
  obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff (s : A) g).mp hs
  by_cases hzero : g ^ k = 0
  · have hz : (0 : A) ∈ Submonoid.powers g := by
      rw [← hzero]
      exact ⟨k, rfl⟩
    letI := LocalizedModule.subsingleton (M := M) hz
    exact ⟨k, 0, Subsingleton.elim _ _⟩
  · have hi : i = k • n :=
      DirectSum.degree_eq_of_mem_mem 𝒜 s.2
        (hk ▸ SetLike.pow_mem_graded k hg) (hk ▸ hzero)
    subst i
    refine ⟨k, a, ?_⟩
    congr 1
    exact Subtype.ext hk.symm

end DegreeZeroModule

end

end AlgebraicGeometry
