/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap67.Lemma_67_28_11_LocallyOfFinitePresentation
public import stacks_project.Chap67.Lemma_67_30_5_Flat
public import stacks_project.Chap67.Lemma_67_37_4_Smooth
public import stacks_project.Chap74.Lemma_74_7_1_InverseImage
public import stacks_project.Chap100.Lemma_100_9_18_SourceLocus
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat.SourceLocus
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Smooth.Flat
import StacksCheckRecall

/-!
# Flat source opens versus the pointwise flat locus

Lemma 100.9.18 applies with `P = Flat`, `Q = ⊤` (the empty condition), and
`R = Flat ⊓ LocallyOfFinitePresentation`. For a morphism of algebraic spaces
the largest open source subspace on which the restriction is flat need not
coincide with the set of points at which the morphism is flat.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MorphismProperty
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Remark 100.9.19: The largest flat source open need not coincide with the
pointwise flat locus. -/

-- Smooth morphisms satisfy both conditions required of the base change.

end AlgebraicGeometry.AlgebraicSpace
