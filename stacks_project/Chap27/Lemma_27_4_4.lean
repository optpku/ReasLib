/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.RelativeSpectrum.Representability
import StacksCheckRecall

/-!
# Lemma 27.4.4 compatibility entry point

The comparison between affine-local realizations and representing schemes is
owned by ReasLib.
-/

@[expose] public section

open CategoryTheory

universe u

/- Lemma 27.4.4: a realization and a scheme representing the relative-spectrum functor are
isomorphic over the base. -/

