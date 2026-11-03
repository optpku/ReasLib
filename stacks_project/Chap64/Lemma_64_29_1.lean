/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CompactSupportCoinvariants
public import stacks_project.Chap64.Lemma_64_29_1_Sheaf
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory CategoryTheory.Action.ModuleCat
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Etale
open AlgebraicGeometry.SchemeOverField
open scoped AlgebraicGeometry

universe u

/- Lemma 64.29.1. Degree-two compactly supported geometric étale cohomology is
canonically isomorphic to geometric coinvariants with inverse cyclotomic twist. -/

