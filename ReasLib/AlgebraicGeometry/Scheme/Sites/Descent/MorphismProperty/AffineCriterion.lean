/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Descent.MorphismProperty

/-!
# Scheme topologies for descent

This module re-exports the scheme descent framework. Its topology index selects the
Zariski, fpqc, fppf, étale, smooth, and syntomic precoverages on schemes.
-/

@[expose] public section

open CategoryTheory

universe u

namespace CategoryTheory.MorphismProperty.SatisfiesDescent

open AlgebraicGeometry

end CategoryTheory.MorphismProperty.SatisfiesDescent
