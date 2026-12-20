/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicTopology.DoldKan.Equivalence
public import ReasLib.AlgebraicTopology.SimplicialObject.EilenbergMacLane.Functor

/-!
@stack 0199

# Normalized Moore complex of an Eilenberg-MacLane object

Applying the normalized Moore functor to `K(B, k)` recovers the chain complex concentrated in
degree `k`.  This file uses Mathlib's initial-face (`d₀`) normalization.  The source final-face
convention is owned by `DoldKan.N.lowerFace` and its source-oriented extension leaves.  This file
owns the functorial comparison and its degreewise object consequences; alternating-face homology
lives in the separate `Homology` module.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open Abelian.DoldKan HomologicalComplex
open scoped Simplicial

noncomputable section

universe v u

namespace CategoryTheory.SimplicialObject.eilenbergMacLane.normalizedMoore

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The normalized Moore complex of the Eilenberg-MacLane functor is naturally isomorphic to the
single-complex functor in its defining degree. -/
@[stacks 0199 "d₀-oriented functorial Eilenberg-MacLane normalized Moore comparison"]
noncomputable def iso (k : ℕ) :
    eilenbergMacLane.functor k ⋙ AlgebraicTopology.normalizedMooreComplex A ≅
      single A (ComplexShape.down ℕ) k :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (single A (ComplexShape.down ℕ) k) equivalence.counitIso ≪≫
      Functor.rightUnitor _

/-- Degree `k` of the normalized Moore complex of `K(B, k)` is canonically isomorphic to `B`. -/
@[stacks 0199 "normalized Moore complex of an Eilenberg-MacLane object"]
noncomputable def objIso (B : A) (k : ℕ) :
    ((AlgebraicTopology.normalizedMooreComplex A).obj (eilenbergMacLane B k)).X k ≅ B :=
  (HomologicalComplex.eval A (ComplexShape.down ℕ) k).mapIso
      ((iso (A := A) k).app B) ≪≫
    singleObjXSelf (ComplexShape.down ℕ) k B

end CategoryTheory.SimplicialObject.eilenbergMacLane.normalizedMoore
