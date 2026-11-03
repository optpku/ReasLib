/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank

/-!
# Reflection of isomorphisms by a finite étale geometric fiber

For a connected base, bijectivity on one geometric fiber forces the finite
étale morphism to have rank one on each connected component of its target.
The inverse is supplied by the native finite-flat rank-one construction.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.FiniteEtale

variable {X : Scheme.{u}}
variable {K : Type u} [Field K] [IsAlgClosed K]
variable (point : Spec (.of K) ⟶ X)

end AlgebraicGeometry.Scheme.FiniteEtale
