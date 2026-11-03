/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.FormalSystem.Etale
import StacksCheckRecall

/-!
# Lemma 77.12.5

In Situation 77.12.1, with `K` as in Lemma 77.12.2, derived global sections of an
étale morphism `U ⟶ X` with `U` quasi-compact and quasi-separated base-change along `A → A_n` to
derived global sections of `ℱ n` on `U_n = U ×_X X_n`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules
open AlgebraicGeometry.AlgebraicSpace.Modules.ProperFlatFormalSystem
open CategoryTheory.DerivedCategory
open Opposite

noncomputable section

universe u

/- Lemma 77.12.5: derived global sections along an étale morphism with
quasi-compact quasi-separated source commute with finite-stage scalar extension. -/

