/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap59.Lemma_59_94_2
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.VanishingCycles.Proper
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.EtaleVanishingCycles

universe u

/- Lemma 59.94.3 (1): specialization on geometric stalks of the derived direct image
is invertible for a proper morphism locally acyclic relative to bounded-below étale
coefficients with torsion cohomology. -/

/- Lemma 59.94.3 (2): cospecialization from geometric-fibre cohomology at `t` to that
at `s` is invertible for a proper morphism locally acyclic relative to bounded-below
étale coefficients with torsion cohomology. -/

