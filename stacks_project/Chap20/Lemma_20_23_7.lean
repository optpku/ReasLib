/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap20.Lemma_20_9_3
public import stacks_project.Chap20.Lemma_20_23_4

@[expose] public section

open CategoryTheory Opposite TopCat.Presheaf TopologicalSpace HomologicalComplex
open CategoryTheory.Limits
open scoped BigOperators ZeroObject

noncomputable section

universe u v

variable {X : TopCat.{u}} {ι : Type v}

variable (U : Opens X) (𝒰 : ι → Opens X)
variable (F : X.Presheaf AddCommGrpCat.{max u v}) (hcover : U = iSup 𝒰)

/- Domain-style sampling for Lemma 20.23.7:
- primary domain: contractibility of the alternating and ordered extended Čech complexes of a
  cover;
- sampled owner declarations:
  `cechAugmentationMap`,
  `alternatingCechAugmentationMap`,
  `alternatingCechComplex`,
  `orderedCechAugmentationMap`,
  `orderedCechComplex`,
  `cechProjectionToOrderedCech`,
  `orderedCechComparison`;
- best owner abstraction: the ordinary extended Čech complex remains at the canonical owner from
  `Lemma_20_9_3`, while the alternating and ordered Čech complexes are reused directly from
  `Definition_20_23_1`, `Definition_20_23_2`, and `Lemma_20_23_4`; this file adds only the
  canonical degree-`0` augmentation maps into those existing complexes, together with the
  source-facing theorem statements about the corresponding `fromSingle₀AsComplex` constructions.

Source/core/bridge triage:
- `source-facing`: Lemma 20.23.7 (1) and (2), asserting contractibility of the alternating and
  ordered extended Čech complexes;
- `core/canonical`: `extendedCechComplex`, `alternatingCechComplex`, and `orderedCechComplex`;
- `bridge/view`: the degree-zero augmentation maps and cocycle formulas used to build the
  alternating and ordered `fromSingle₀AsComplex` constructions.

Primitive data versus derived API:
- primitive data: the open `U`, the family `𝒰`, the presheaf `F`, and the cover equality
  `hcover : U = iSup 𝒰`;
- derived API: the alternating and ordered degree-zero augmentation maps, their cocycle
  statements, and the two source-facing contractibility theorems. -/

theorem isAlternatingCechCochain_degreeZero (s : cechTerm 𝒰 F 0) :
    IsAlternatingCechCochain 𝒰 F 0 s := by
  constructor
  · intro σ hσ
    exfalso
    apply hσ
    intro a b hab
    fin_cases a
    fin_cases b
    rfl
  · intro σ τ
    have hτ : τ = 1 := by
      ext i
      fin_cases i
      simp
    subst hτ
    simp
    rfl

-- Proof sketch: compare the extended alternating Čech complex with the ordinary extended Čech
-- complex and transport the explicit contracting homotopy from the ordinary case.

section

variable [LinearOrder ι]

-- Proof sketch: transport the alternating contractibility witness across the
-- ordered/alternating comparison after adjoining `F(U)` in degree `-1`.

end

end
