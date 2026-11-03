/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.SpectralSequence.Presentation

/-!
# Morphisms of Presented Spectral Sequences

This file records when a spectral-sequence morphism is induced pagewise by a filtered-complex
morphism relative to chosen explicit page presentations.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace FilteredComplex

namespace Page.Presentation.Map

namespace IsInduced

end IsInduced

end Page.Presentation.Map

end FilteredComplex

end CategoryTheory
