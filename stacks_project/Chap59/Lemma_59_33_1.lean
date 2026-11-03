/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.StrictHenselization

import StacksCheckRecall

open CategoryTheory Opposite
open AlgebraicGeometry

universe u v

@[expose] public section

/- Lemma 59.33.1: the stalk of the étale structure sheaf at a geometric point is identified with
the strict henselization of the local ring at its image. -/

