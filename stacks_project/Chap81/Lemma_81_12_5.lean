/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.BeauvilleLaszlo.AffineDiagonal
import StacksCheckRecall

/-!
# Lemma 81.12.5

For a Beauville–Laszlo glueing pair, the canonical functor
`Over (space R) ⥤ category R' f` is fully faithful on the full subcategory of
glueable algebraic spaces over `X` with affine relative diagonal.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Limits
open AlgebraicGeometry.AlgebraicSpace.BeauvilleLaszloGlueing

noncomputable section

universe u

/- Lemma 81.12.5: the canonical Beauville–Laszlo functor induces bijections on
morphisms between glueable algebraic spaces when the target has affine relative
diagonal. In particular, its restriction to glueable spaces with affine relative
diagonal is fully faithful. -/

