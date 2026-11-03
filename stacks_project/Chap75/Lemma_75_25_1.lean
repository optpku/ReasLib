/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Perfect.Pushforward.Tensor.FinitePresentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.CohomologyBaseChange.TensorPushforward

/-!
# Perfect derived pushforward of a tensor with a bounded relatively flat finitely presented complex

Along a morphism of finite presentation of algebraic spaces, the derived pushforward of the
derived tensor of a perfect object with a bounded complex of finitely presented modules that
are flat over the target with support proper over the target is perfect, and its formation
commutes with arbitrary base change.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory Limits
open CategoryTheory.DerivedCategory CategoryTheory.DerivedCategory.DerivedTensor
open TopologicalSpace

noncomputable section

universe u

/- Lemma 75.25.1: the derived pushforward of a perfect object tensored with a bounded,
degreewise finitely presented relatively flat complex with proper support is perfect. -/

/- Perfectness supplies quasi-coherent cohomology of E, so it can be viewed as an object
of DerivedQCoh X without imposing an independent quasi-coherence hypothesis. -/

/- The arbitrary-base-change conclusion follows from the canonical general theorem below.
Finite presentation of f supplies quasi-compactness and quasi-separatedness. Boundedness
of G supplies bounded-aboveness via CochainComplex.bounded_iff, and finite presentation of
each module supplies quasi-coherence. The preceding implication bundles E as
⟨E, hE.quasiCoherent⟩ : DerivedQCoh X. The canonical comparison uses derived pullback of E
and ordinary termwise pullback of G, for every cartesian square. -/

