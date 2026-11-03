/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.K0.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.ClosedImmersion.CoherentSupport
public import ReasLib.CategoryTheory.Abelian.GrothendieckGroup.Functor

/-!
# Grothendieck groups of coherent sheaves with support

This file defines the Grothendieck group of coherent module sheaves supported on a prescribed
subset and the homomorphism induced by coherent pushforward along a closed immersion.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

namespace K0'WithSupport

variable {X Z : Scheme.{u}}

end K0'WithSupport

end AlgebraicGeometry.Scheme
