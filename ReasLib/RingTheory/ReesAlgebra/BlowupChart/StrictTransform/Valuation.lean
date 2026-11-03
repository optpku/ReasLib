/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.ReesAlgebra.BlowupChart.BaseChange
public import ReasLib.RingTheory.ReesAlgebra.BlowupChart.StrictTransform
public import ReasLib.RingTheory.ReesAlgebra.BlowupChart.Valuation

/-!
# Valuation flattening by strict transforms

This leaf supplies the canonical source-chart actions on a base-changed strict transform and the
valuation-theoretic flattening statement.

@stack 053I
-/

@[expose] public section

open scoped AffineBlowupChart

noncomputable section

universe u v w x

namespace AffineBlowupChart.BaseChange

end AffineBlowupChart.BaseChange

namespace AffineBlowupChart.Valuation

end AffineBlowupChart.Valuation
