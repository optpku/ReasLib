/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.CechSpectralSequence
import StacksCheckRecall

/-!
# Cohomology of algebraic stacks via a relative Čech nerve

A smooth surjective 1-morphism of algebraic stacks that is representable by
algebraic spaces computes étale cohomology of an abelian étale sheaf from the
relative Čech nerve. The same holds in the fppf topology for a surjective flat
morphism locally of finite presentation.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped Bicategory Simplicial

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} {U X : GroupoidsOver S}

/- Proposition 96.20.1 (1): The relative Čech spectral sequence for etale cohomology. -/

/- Proposition 96.20.1 (2): The relative Čech spectral sequence for fppf cohomology. -/

end AlgebraicGeometry.GroupoidsOver
