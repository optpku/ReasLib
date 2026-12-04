/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Etale.Neighborhood
public import ReasLib.AlgebraicGeometry.Scheme.Module.CompleteDevissage.BaseChange

/-!
# Étale neighbourhoods and base change of complete dévissages

This module re-exports étale neighbourhoods of a point, including the
elementary neighbourhoods that induce an isomorphism on residue fields
at the chosen point. It also re-exports complete dévissages over a
pointed base and the imports for pulling back their stages along an
affine pointed base change.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

end AlgebraicGeometry.Scheme.Modules
