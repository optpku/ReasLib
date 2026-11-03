/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.FormalCompletion.Cohomology
public import stacks_project.Chap38.Lemma_38_29_2
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.DerivedCategory
open RingedSite.Hom.DerivedAdjunction
open RingedSpace.moduleDerivedPushforward.Composition

noncomputable section

universe u

/- Lemma 38.29.3 (1): in a formal-completion system, tensoring the
quasi-coherent coreflection of the homotopy limit with a perfect complex has
pseudo-coherent derived global sections over the limit ring. -/

/- Lemma 38.29.3 (2): at every infinitesimal stage, derived base change of
these global sections is isomorphic to the global sections of the stagewise
tensor product with the derived pullback of the perfect complex. -/

