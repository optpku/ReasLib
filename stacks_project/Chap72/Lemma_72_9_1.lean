/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ZeroDimensional

/-!
# Dimension zero algebraic spaces

An algebraic space of dimension zero that is absolutely quasi-separated, locally
of finite type over a field, or Noetherian is a separated scheme, and every
quasi-compact open subspace is affine.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 72.9.1 (1): An absolutely quasi-separated algebraic space of étale Krull
dimension zero is a separated scheme, and every quasi-compact open is affine. -/

/- Lemma 72.9.1 (2): An algebraic space of étale Krull dimension zero that is
locally of finite type over a field is a separated scheme, and every
quasi-compact open is affine. -/

/- Lemma 72.9.1 (3): A Noetherian algebraic space of étale Krull dimension zero
is a separated scheme, and every quasi-compact open is affine. -/

end AlgebraicGeometry.AlgebraicSpace
