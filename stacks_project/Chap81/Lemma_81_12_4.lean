/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.BeauvilleLaszlo.GlueableFunctor

/-!
# Lemma 81.12.4

For a Beauville–Laszlo glueing pair, the canonical functor
`Over (space R) ⥤ category R' f` is faithful on the full subcategory of
glueable algebraic spaces over `X`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.BeauvilleLaszloGlueing

noncomputable section

universe u

/- Lemma 81.12.4: let `(algebraMap R R', f)` be a glueing pair. The canonical
functor on glueable algebraic spaces over `Spec R` is faithful. -/

