/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Finite.Explicit
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.Graded
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

open PullbackTilde

/- Lemma 30.19.3 (1): let `A` be a Noetherian ring, `B` a finitely generated nonnegatively
graded `A`-algebra, and `f : X ⟶ Spec(A)` a proper morphism. Set `𝓑` to the pullback along `f` of the associated sheaf of `B`. If
`ℱ` is a quasicoherent finite-type graded `𝓑`-module, then for every `p ≥ 0` the graded
cohomology `H^p(X, ℱ)` is finite over the canonical `B`-action induced by this pullback. -/

/- Lemma 30.19.3 (2): under the same hypotheses, if `𝓛` is an ample invertible `𝒪_X`-module,
then there exists an integer `d₀` such that `H^p(X, ℱ ⊗ 𝓛^⊗ d) = 0` for all `p > 0` and all
`d ≥ d₀`. -/

end AlgebraicGeometry.Scheme.Modules
