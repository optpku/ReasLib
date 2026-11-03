/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Homology.SpectralSequence.PageFiltration
public import ReasLib.CategoryTheory.Subobject.Quotient.Intersection

/-!
# Limit Stages of a Spectral Sequence

@stack 012Q

Ordinary spectral-sequence limit stages are the coordinatewise specialization of the neutral
`HomologyPageTower.LimitStages` API.  This file keeps the `pq`-indexed surface convenient for
spectral-sequence consumers without duplicating the universal-property machinery.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory
namespace SpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {κ : Type*} {c : ℤ → ComplexShape κ}

namespace LimitStages.Data

variable {E : SpectralSequence C c 1}

namespace InfinityPage

end InfinityPage

end LimitStages.Data

namespace LimitStages

variable {E : SpectralSequence C c 1}

namespace InfinityPage

end InfinityPage

end LimitStages

section Canonical

variable [LocallySmall.{v} C] [WellPowered.{v} C]
  [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]

end Canonical

end SpectralSequence
end CategoryTheory
