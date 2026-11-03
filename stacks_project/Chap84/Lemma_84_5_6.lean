/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SmallToBig.Proper
import StacksCheckRecall

/-!
# Proper direct images on small and big étale sites

For a proper morphism of algebraic spaces, small and big étale direct images
agree after inverse image along `π`, on sheaves of sets, on `D⁺` with torsion
cohomology, and on all of `D` when the morphism is finite.
-/

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Etale
open CategoryTheory CategoryTheory.Sheaf

universe u

/- Lemma 84.5.6 (1): the canonical comparison on sheaves of sets is invertible
for a proper morphism of algebraic spaces over any scheme. -/

/- Part (2): the canonical comparison is invertible on bounded-below complexes
whose cohomology sheaves are locally torsion. -/

/- Part (3): for a finite morphism, the canonical comparison is invertible on
every unbounded complex, with no torsion restriction. -/

