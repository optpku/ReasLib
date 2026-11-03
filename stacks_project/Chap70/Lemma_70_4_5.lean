/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.LimitPreservation.Qcqs
import StacksCheckRecall

/-!
# Characterisation of locally of finite presentation via qcqs affine-transition limits

For a morphism of algebraic spaces over a scheme, the following three conditions
are equivalent: being locally of finite presentation, being limit preserving as
a transformation of functors of points, and yielding a fibre-product Hom-square
on every directed inverse limit of quasi-compact quasi-separated algebraic spaces
with affine transition morphisms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u

/- Lemma 70.4.5: The local finite presentation and relative limit preservation
conditions are also equivalent to the canonical Hom-square being a fibre product
for every directed inverse limit of quasi-compact quasi-separated algebraic spaces
with affine transition morphisms. -/

