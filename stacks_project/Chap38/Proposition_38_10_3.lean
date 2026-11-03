/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat.EtaleNeighborhood
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Proposition 38.10.3: a finite-type quasicoherent module that is flat at `x` over a
locally finitely presented morphism becomes finitely presented and flat on an open
neighborhood of the unique point over `x`, after an elementary étale refinement followed
by base change to the spectrum of the selected stalk. -/

