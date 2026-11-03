/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.OpenFiniteEtale
public import ReasLib.AlgebraicGeometry.Scheme.Etale.CubicCover
import StacksCheckRecall

/-!
# Lemma [Stacks 0HAR]

The étale cover obtained by deleting the ramified point of a cubic cover of a
smooth connected affine complex curve cannot be refined by any finite
composition of open immersions and finite étale morphisms.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

/- Lemma [Stacks 0HAR]
The étale cover `U ⟶ X` cannot be refined by any finite composition of open immersions
and finite étale morphisms. -/

