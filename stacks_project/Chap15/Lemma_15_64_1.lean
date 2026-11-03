/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.ConvergenceCriteria
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 15.64.1 (0H7W)

The source Kunneth spectral sequence is the associated spectral sequence of the filtered tensor
model. Its two eventual stage hypotheses are converted to the canonical stage-cohomology
conditions, after which boundedness of the page-one tail, finite induced cohomology filtrations,
and convergence are exactly the shared `FilteredComplex.StageCohomology` API.

@stack 0H7W
-/

open CategoryTheory

universe v u

/- Lemma 15.64.1: eventual acyclicity of high stages gives eventual cohomology vanishing. -/

/- Lemma 15.64.1: eventual quasi-isomorphism of low stages gives cohomology stabilization. -/

/- Lemma 15.64.1: the page-one tail of the associated spectral sequence is bounded. -/

/- Lemma 15.64.1: the induced cohomology filtrations are finite. -/

/- Lemma 15.64.1: the associated spectral sequence converges to filtered-complex cohomology. -/

/- The finite-filtration specialization in Lemma 15.64.1. -/

