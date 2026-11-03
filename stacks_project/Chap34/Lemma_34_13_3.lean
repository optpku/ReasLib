/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Extension.Standard.Sheaf
import StacksCheckRecall

/-!
# Lemma 34.13.3

Source bridge to the standard-cover sheaf test for extensions of functors on
schemes over a base.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite
open CategoryTheory.ObjectProperty

universe u v

/- Lemma 34.13.3: a Zariski extension satisfying descent for finite standard
covers of suitably presented affine schemes is a sheaf for the selected
standard topology. -/

