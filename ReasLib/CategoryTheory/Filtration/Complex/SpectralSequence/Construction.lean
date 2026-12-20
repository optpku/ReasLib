/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.Definition
public import ReasLib.CategoryTheory.Filtration.HomologicalComplex.Functors
public import Mathlib.Algebra.Homology.HomotopyCategory.SpectralObject
public import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import Mathlib.Algebra.Homology.SpectralObject.FirstPage
public import Mathlib.CategoryTheory.IsomorphismClasses

/-!
# The spectral sequence of a filtered cochain complex

The increasing diagram of stages indexed by negated integers gives a mapping-cone
spectral object. Its cohomology produces the spectral sequence starting at the first page.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe v u

namespace CategoryTheory.FilteredComplex.ExplicitSpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The integer index recipe for the first-page cohomological spectral sequence,
with total degree `p + q` and differential degree `(r, 1 - r)`. -/
def pageOneData :
    Abelian.SpectralObject.SpectralSequenceDataCore ℤ
      (fun r ↦ ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) 1 where
  deg pq := pq.1 + pq.2
  i₀ r pq hr := -pq.1 - r
  i₁ pq := -pq.1 - 1
  i₂ pq := -pq.1
  i₃ r pq hr := -pq.1 + r - 1
  le₀₁ r pq hr := by lia
  le₁₂ pq := by lia
  le₂₃ r pq hr := by lia
  hc := by rintro r pq _ rfl hr; dsimp; lia
  hc₀₂ := by rintro r pq _ rfl hr; dsimp; lia
  hc₁₃ := by rintro r pq _ rfl hr; dsimp; lia
  antitone_i₀ r r' pq hr hrr' := by lia
  monotone_i₃ r r' pq hr hrr' := by lia
  i₀_prev := by rintro r r' pq _ rfl hrr' hr; dsimp; lia +mbtc
  i₃_next := by rintro r r' pq _ rfl hrr' hr; dsimp; lia +mbtc

end CategoryTheory.FilteredComplex.ExplicitSpectralSequence
