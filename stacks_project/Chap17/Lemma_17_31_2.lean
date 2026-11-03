/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.NaiveCotangent.Presentation.Derived
import StacksCheckRecall

@[expose] public section

open SheafOfModules.RingedSite

/- Lemma 17.31.2 (08TL): a locally surjective presentation of a sheaf of algebras computes its
canonical naive cotangent complex. The site-level ReasLib theorem specializes directly to an
opens site. -/

