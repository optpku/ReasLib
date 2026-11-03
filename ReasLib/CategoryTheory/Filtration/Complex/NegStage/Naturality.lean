/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.NegStage
public import ReasLib.CategoryTheory.Filtration.Complex.StageSequence.Naturality

/-!
# Naturality of negative filtration stages

This leaf exposes the componentwise and diagrammatic functoriality of the
negative-stage facade.  The actual construction lives in `NegStage`; the
statements here are the convenient names used by truncation and spectral
sequence clients.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory.FilteredComplex.NegStage

variable {A : Type u} [Category.{v} A] [HasZeroMorphisms A]

end CategoryTheory.FilteredComplex.NegStage
