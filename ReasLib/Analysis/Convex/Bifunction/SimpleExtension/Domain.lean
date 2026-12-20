/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.Domain
public import ReasLib.Analysis.Convex.Bifunction.SimpleExtension

/-!
# Saddle domains of simple extensions

For a kernel that is finite on a product of nonempty sets `C ×ˢ D`, both the
lower and upper simple extensions have first saddle domain `C` and second
saddle domain `D`. These domains are determined by strict bounds on entire
slices, above `-∞` in the first case and below `+∞` in the second.

The saddle effective domain is therefore `C ×ˢ D` for each extension. Its
nonemptiness gives properness in the sense of `IsProperSaddleFunction`.
-/

@[expose] public section

namespace Bifunction

variable {U V : Type*}

/-- If `D` is nonempty and `J` is finite on `C ×ˢ D`, the lower simple extension is strictly
above bottom at every second coordinate exactly at the first coordinates in `C`. -/
lemma saddleFirstDomain_lowerSimpleExtension
    {C : Set U} {D : Set V}
    (hDne : D.Nonempty)
    (J : U → V → EReal)
    (hJfinite : ∀ u ∈ C, ∀ v ∈ D, (⊥ : EReal) < J u v ∧ J u v < (⊤ : EReal)) :
    saddleFirstDomain (lowerSimpleExtension C D J) = C := by
  ext u
  constructor
  · intro hu
    by_contra huC
    rcases hDne with ⟨v, hv⟩
    have hbot : lowerSimpleExtension C D J u v = ⊥ := by
      simp [lowerSimpleExtension, huC]
    have hgt : lowerSimpleExtension C D J u v > ⊥ := hu v
    rw [hbot] at hgt
    simp at hgt
  · intro hu v
    by_cases hv : v ∈ D
    · rw [lowerSimpleExtension_apply_of_mem hu hv]
      exact (hJfinite u hu v hv).1
    · -- Outside `D`, the lower simple extension is `⊤`, which certainly lies above `⊥`.
      simp [lowerSimpleExtension, hu, hv]

/-- If `C` is nonempty and `J` is finite on `C ×ˢ D`, the lower simple extension is strictly
below top at every first coordinate exactly at the second coordinates in `D`. -/
lemma saddleSecondDomain_lowerSimpleExtension
    {C : Set U} {D : Set V}
    (hCne : C.Nonempty)
    (J : U → V → EReal)
    (hJfinite : ∀ u ∈ C, ∀ v ∈ D, (⊥ : EReal) < J u v ∧ J u v < (⊤ : EReal)) :
    saddleSecondDomain (lowerSimpleExtension C D J) = D := by
  ext v
  constructor
  · intro hv
    by_contra hvD
    rcases hCne with ⟨u, hu⟩
    have htop : lowerSimpleExtension C D J u v = ⊤ := by
      simp [lowerSimpleExtension, hu, hvD]
    have hlt : lowerSimpleExtension C D J u v < (⊤ : EReal) := hv u
    rw [htop] at hlt
    simp at hlt
  · intro hv u
    by_cases hu : u ∈ C
    · -- On `C × D`, the lower simple extension again agrees with `J`.
      rw [lowerSimpleExtension_apply_of_mem hu hv]
      exact (hJfinite u hu v hv).2
    · -- Outside `C`, the lower simple extension is `⊥`, which is still strictly below `⊤`.
      simp [lowerSimpleExtension, hu]

/-- If `D` is nonempty and `J` is finite on `C ×ˢ D`, the upper simple extension is strictly
above bottom at every second coordinate exactly at the first coordinates in `C`. -/
lemma saddleFirstDomain_upperSimpleExtension
    {C : Set U} {D : Set V}
    (hDne : D.Nonempty)
    (J : U → V → EReal)
    (hJfinite : ∀ u ∈ C, ∀ v ∈ D, (⊥ : EReal) < J u v ∧ J u v < (⊤ : EReal)) :
    saddleFirstDomain (upperSimpleExtension C D J) = C := by
  ext u
  constructor
  · intro hu
    by_contra huC
    rcases hDne with ⟨v, hv⟩
    have hbot : upperSimpleExtension C D J u v = ⊥ := by
      simp [upperSimpleExtension, hv, huC]
    have hgt : upperSimpleExtension C D J u v > ⊥ := hu v
    rw [hbot] at hgt
    simp at hgt
  · intro hu v
    by_cases hv : v ∈ D
    · -- On `C × D`, the upper simple extension reduces to the original finite kernel.
      rw [upperSimpleExtension_apply_of_mem hu hv]
      exact (hJfinite u hu v hv).1
    · -- Outside `D`, the upper simple extension is `⊤`, which still lies above `⊥`.
      simp [upperSimpleExtension, hv]

/-- A point in the first ambient type rules out second coordinates outside `D` from the
upper extension's second domain, which equals `D` for a kernel finite on the product. -/
private lemma saddleSecondDomain_upperSimpleExtension_of_point
    {C : Set U} {D : Set V}
    (u₀ : U) (J : U → V → EReal)
    (hJfinite : ∀ u ∈ C, ∀ v ∈ D, (⊥ : EReal) < J u v ∧ J u v < (⊤ : EReal)) :
    saddleSecondDomain (upperSimpleExtension C D J) = D := by
  ext v
  constructor
  · intro hv
    by_contra hvD
    have htop : upperSimpleExtension C D J u₀ v = ⊤ := by
      simp [upperSimpleExtension, hvD]
    have hlt : upperSimpleExtension C D J u₀ v < (⊤ : EReal) := hv u₀
    rw [htop] at hlt
    simp at hlt
  · intro hv u
    by_cases hu : u ∈ C
    · -- On `C × D`, the upper simple extension agrees with `J`.
      rw [upperSimpleExtension_apply_of_mem hu hv]
      exact (hJfinite u hu v hv).2
    · -- At `u ∉ C` and `v ∈ D`, the upper simple extension is `⊥`, hence still below `⊤`.
      simp [upperSimpleExtension, hu, hv]

/-- If the first ambient type is inhabited and `J` is finite on `C ×ˢ D`, the upper simple
extension is strictly below top at every first coordinate exactly at the second coordinates in `D`. -/
lemma saddleSecondDomain_upperSimpleExtension
    [Nonempty U] {C : Set U} {D : Set V}
    (J : U → V → EReal)
    (hJfinite : ∀ u ∈ C, ∀ v ∈ D, (⊥ : EReal) < J u v ∧ J u v < (⊤ : EReal)) :
    saddleSecondDomain (upperSimpleExtension C D J) = D := by
  obtain ⟨u₀⟩ := ‹Nonempty U›
  exact saddleSecondDomain_upperSimpleExtension_of_point u₀ J hJfinite

/-- The lower simple extension of a kernel finite on a nonempty product has saddle effective
domain equal to that product. -/
lemma saddleEffectiveDomain_lowerSimpleExtension
    {C : Set U} {D : Set V}
    (hCne : C.Nonempty) (hDne : D.Nonempty)
    (J : U → V → EReal)
    (hJfinite : ∀ u ∈ C, ∀ v ∈ D, (⊥ : EReal) < J u v ∧ J u v < (⊤ : EReal)) :
    saddleEffectiveDomain (lowerSimpleExtension C D J) = C ×ˢ D := by
  rw [saddleEffectiveDomain,
    saddleFirstDomain_lowerSimpleExtension hDne J hJfinite,
    saddleSecondDomain_lowerSimpleExtension hCne J hJfinite]

/-- With an inhabited first ambient type and nonempty `D`, the upper simple extension of a kernel
finite on `C ×ˢ D` has saddle effective domain `C ×ˢ D`. -/
lemma saddleEffectiveDomain_upperSimpleExtension
    [Nonempty U] {C : Set U} {D : Set V}
    (hDne : D.Nonempty)
    (J : U → V → EReal)
    (hJfinite : ∀ u ∈ C, ∀ v ∈ D, (⊥ : EReal) < J u v ∧ J u v < (⊤ : EReal)) :
    saddleEffectiveDomain (upperSimpleExtension C D J) = C ×ˢ D := by
  rw [saddleEffectiveDomain,
    saddleFirstDomain_upperSimpleExtension hDne J hJfinite,
    saddleSecondDomain_upperSimpleExtension J hJfinite]

/-- For a kernel finite on a nonempty product `C ×ˢ D`, the two simple extensions both have
coordinate domains `C` and `D` and saddle effective domain `C ×ˢ D`. -/
lemma simpleExtensions_saddleDomains
    {C : Set U} {D : Set V}
    (hCne : C.Nonempty) (hDne : D.Nonempty)
    (J : U → V → EReal)
    (hJfinite : ∀ u ∈ C, ∀ v ∈ D, (⊥ : EReal) < J u v ∧ J u v < (⊤ : EReal)) :
    saddleFirstDomain (lowerSimpleExtension C D J) = C ∧
      saddleSecondDomain (lowerSimpleExtension C D J) = D ∧
      saddleEffectiveDomain (lowerSimpleExtension C D J) = C ×ˢ D ∧
      saddleFirstDomain (upperSimpleExtension C D J) = C ∧
      saddleSecondDomain (upperSimpleExtension C D J) = D ∧
      saddleEffectiveDomain (upperSimpleExtension C D J) = C ×ˢ D := by
  obtain ⟨u₀, hu₀⟩ := hCne
  have hUpperFirst := saddleFirstDomain_upperSimpleExtension hDne J hJfinite
  have hUpperSecond := saddleSecondDomain_upperSimpleExtension_of_point u₀ J hJfinite
  exact ⟨saddleFirstDomain_lowerSimpleExtension hDne J hJfinite,
    saddleSecondDomain_lowerSimpleExtension ⟨u₀, hu₀⟩ J hJfinite,
    saddleEffectiveDomain_lowerSimpleExtension ⟨u₀, hu₀⟩ hDne J hJfinite,
    hUpperFirst, hUpperSecond, by rw [saddleEffectiveDomain, hUpperFirst, hUpperSecond]⟩

/-- A kernel is proper if its saddle effective domain is a product of two nonempty sets. -/
private lemma isProper_of_saddleEffectiveDomain_eq_prod
    {K : U → V → EReal}
    {C : Set U} {D : Set V}
    (hCne : C.Nonempty) (hDne : D.Nonempty)
    (hDom : saddleEffectiveDomain K = C ×ˢ D) :
    IsProperSaddleFunction K := by
  rw [IsProperSaddleFunction, hDom]
  intro hEmpty
  rcases hCne with ⟨u, hu⟩
  rcases hDne with ⟨v, hv⟩
  have hMem : (u, v) ∈ C ×ˢ D := by
    exact ⟨hu, hv⟩
  simp [hEmpty] at hMem

/-- The lower simple extension of a kernel finite on a nonempty product is proper. -/
lemma isProper_lowerSimpleExtension
    {C : Set U} {D : Set V}
    (hCne : C.Nonempty) (hDne : D.Nonempty)
    (J : U → V → EReal)
    (hJfinite : ∀ u ∈ C, ∀ v ∈ D, (⊥ : EReal) < J u v ∧ J u v < (⊤ : EReal)) :
    IsProperSaddleFunction (lowerSimpleExtension C D J) := by
  exact
    isProper_of_saddleEffectiveDomain_eq_prod hCne hDne
      (saddleEffectiveDomain_lowerSimpleExtension
        hCne hDne J hJfinite)

/-- The upper simple extension of a kernel finite on a nonempty product is proper. -/
lemma isProper_upperSimpleExtension
    {C : Set U} {D : Set V}
    (hCne : C.Nonempty) (hDne : D.Nonempty)
    (J : U → V → EReal)
    (hJfinite : ∀ u ∈ C, ∀ v ∈ D, (⊥ : EReal) < J u v ∧ J u v < (⊤ : EReal)) :
    IsProperSaddleFunction (upperSimpleExtension C D J) := by
  obtain ⟨u₀, hu₀⟩ := hCne
  apply isProper_of_saddleEffectiveDomain_eq_prod ⟨u₀, hu₀⟩ hDne
  rw [saddleEffectiveDomain, saddleFirstDomain_upperSimpleExtension hDne J hJfinite,
    saddleSecondDomain_upperSimpleExtension_of_point u₀ J hJfinite]

/-- For a kernel finite on a nonempty product `C ×ˢ D`, both simple extensions are proper,
with coordinate domains `C` and `D` and saddle effective domain `C ×ˢ D`. -/
lemma simpleExtensions_saddleDomains_and_proper
    {C : Set U} {D : Set V}
    (hCne : C.Nonempty) (hDne : D.Nonempty)
    (J : U → V → EReal)
    (hJfinite : ∀ u ∈ C, ∀ v ∈ D, (⊥ : EReal) < J u v ∧ J u v < (⊤ : EReal)) :
    saddleFirstDomain (lowerSimpleExtension C D J) = C ∧
      saddleSecondDomain (lowerSimpleExtension C D J) = D ∧
      saddleEffectiveDomain (lowerSimpleExtension C D J) = C ×ˢ D ∧
      IsProperSaddleFunction (lowerSimpleExtension C D J) ∧
      saddleFirstDomain (upperSimpleExtension C D J) = C ∧
      saddleSecondDomain (upperSimpleExtension C D J) = D ∧
      saddleEffectiveDomain (upperSimpleExtension C D J) = C ×ˢ D ∧
      IsProperSaddleFunction (upperSimpleExtension C D J) := by
  rcases
      simpleExtensions_saddleDomains hCne hDne J hJfinite with
    ⟨hLowerDom1, hLowerDom2, hLowerDom, hUpperDom1, hUpperDom2, hUpperDom⟩
  have hLowerProper :
      IsProperSaddleFunction (lowerSimpleExtension C D J) := by
    exact isProper_lowerSimpleExtension hCne hDne J hJfinite
  have hUpperProper :
      IsProperSaddleFunction (upperSimpleExtension C D J) := by
    exact isProper_upperSimpleExtension hCne hDne J hJfinite
  exact ⟨hLowerDom1, hLowerDom2, hLowerDom, hLowerProper,
    hUpperDom1, hUpperDom2, hUpperDom, hUpperProper⟩

end Bifunction
