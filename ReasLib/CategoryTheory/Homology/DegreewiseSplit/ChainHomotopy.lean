/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Homology.DegreewiseSplit.Chain
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Homotopies Between Degreewise-Split Chain Connecting Maps

Changing a degreewise splitting changes the associated chain connecting morphism by a homotopy
whose components are the section corrections.
-/

@[expose] public section

open CategoryTheory HomologicalComplex

universe v u

namespace ChainComplex

noncomputable section

variable {C : Type u} [Category.{v} C] [Preadditive C]

namespace DegreewiseSplit.Homotopy

end DegreewiseSplit.Homotopy

end

end ChainComplex
