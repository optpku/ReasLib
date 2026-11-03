/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Sites.Extension.Standard.Sheaf
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.ObjectProperty

universe u v

/- Lemma 34.13.4: a sheaf on a localized big site satisfying directed-affine-limit
preservation has a sheaf extension for the same standard topology. -/

