/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.SectionsWithSupport.Pushforward
import StacksCheckRecall

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

open SheafOfModules.ClosedSubset.SectionsWithSupport
open AlgebraicGeometry.Scheme.Modules

/-
Lemma 28.24.7: for a quasi-compact and quasi-separated morphism `f : X ⟶ Y`, the pushforward
of the subsheaf of `ℱ` supported in `f ⁻¹' Z` is, sectionwise on every open of `Y`, the subsheaf
of `f_* ℱ` supported in `Z`.
-/

