/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DiscreteValuationRing.Localization.ReducedQuotient
public import ReasLib.RingTheory.DiscreteValuationRing.Extension.UniformizerRoot
public import ReasLib.RingTheory.DiscreteValuationRing.Extension.FieldRamification


/-!
# Uniformizer roots and tame ramification

This module re-exports the construction of extensions obtained by adjoining a root of a
discrete valuation ring uniformizer, together with field ramification over a discrete
valuation ring. The field ramification API includes the condition that a degree be prime to
the residue characteristic and the unramifiedness predicate for fraction-field extensions.
-/

@[expose] public section

universe u

noncomputable section

namespace DVR.UniformizerRoot

end DVR.UniformizerRoot
