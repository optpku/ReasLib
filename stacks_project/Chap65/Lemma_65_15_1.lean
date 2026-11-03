/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChangeOfSite
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u v

/- Lemma 65.15.1 (1): inverse image along the inclusion of two big fppf sites
preserves representability. The compatibility isomorphism e identifies the image
object with the same underlying scheme over the image of S. -/

/- Lemma 65.15.1 (2): inverse image along a scheme-compatible inclusion of two
big fppf sites sends an algebraic-space sheaf over S to an algebraic-space sheaf
over the same scheme in the larger site. -/

