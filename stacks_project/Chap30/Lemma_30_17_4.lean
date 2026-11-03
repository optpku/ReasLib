/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Module.GradedSections.Cohomology.Affine
import StacksCheckRecall

open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules.GradedSections
open scoped AlgebraicGeometry DirectSum

noncomputable section

universe u

/- Lemma 30.17.4: let `X` be a quasi-compact and quasi-separated scheme, let `L` be an
invertible `𝒪_X`-module, and let `s ∈ Γ(X, L)` have affine nonvanishing open. For
every quasicoherent `𝒪_X`-module `F`, every `p > 0`, and every `ξ ∈ H^p(X, F)`,
some nonnegative power of `s` annihilates `ξ` in `H^p(X, F ⊗ L^n)`. -/

