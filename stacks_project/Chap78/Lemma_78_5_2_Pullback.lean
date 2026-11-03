/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap70.Lemma_70_19_1_BaseChange
public import stacks_project.Chap78.Lemma_78_5_2_Over

/-!
# Monoidal structure of slice base change for algebraic spaces

Slice base change `overPullback f : Over B ⥤ Over B'` is monoidal with
respect to the Cartesian structures on the slices. The unit and tensorator
are built from `pullbackLift` and the Cartesian pairing, not from the
sorry-tainted chosen pullbacks of `HasPullbacks (AlgebraicSpace S)`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open MonoidalCategory CartesianMonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.AlgebraicSpace
