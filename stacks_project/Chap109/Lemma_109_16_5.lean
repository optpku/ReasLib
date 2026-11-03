/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Curve.SmoothH0.Genus

/-!
# Smooth curves of a given genus

The smooth proper curve locus decomposes into clopen loci of fixed genus.
The relative-dimension-one condition is inherited from the preceding definition
of `ℳ = 𝒞urves^{smooth, h0}` and is retained in the family criterion.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CategoryTheory.ObjectProperty
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Spaces.Curves

/- Lemma 109.16.5 (1): the smooth proper curve locus decomposes into
pairwise disjoint clopen genus loci, with membership characterized under every
cartesian morphism of families. -/

/- Lemma 109.16.5 (2): a family belongs to the smooth genus-`g` locus
precisely when it has universally trivial structure-sheaf pushforward, is
smooth of relative dimension one, and has first higher direct image of rank `g`. -/

/- Lemma 109.16.5 (3): for a proper scheme of dimension at most one over a
field, membership in the smooth genus-`g` locus is equivalent to the four
smoothness, dimension, global-functions, geometric-connectedness,
geometric-integrality, and algebraic-closure characterizations of genus `g`. -/

end AlgebraicGeometry.AlgebraicSpace.Spaces.Curves
