/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Curve.Semistable.Genus
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.ObjectProperty
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Spaces.Curves

/- Lemma 109.21.4 (1): the semistable curve locus decomposes into
pairwise disjoint open-and-closed positive-genus loci. -/

/- Lemma 109.21.4 (2): a family belongs to the genus-`g` locus precisely
when it is semistable and `R¹ f_* 𝒪_X` is finite locally free of rank `g`. -/

/- Lemma 109.21.4 (3): over a field, the genus-`g` locus is characterized
by nodality, dimension one, constant global functions, genus `g`, and no
rational tails. -/

/- Lemma 109.21.4 (4): over a field, the genus-`g` locus is characterized
by nodality, dimension one, constant global functions, genus `g`, and global
generation of all dualizing tensor powers of exponent at least two. -/

end AlgebraicGeometry.AlgebraicSpace.Spaces.Curves
