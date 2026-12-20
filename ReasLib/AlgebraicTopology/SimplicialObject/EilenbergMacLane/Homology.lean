/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence
public import ReasLib.AlgebraicTopology.DoldKan.HomotopyEquivalence
public import ReasLib.AlgebraicTopology.SimplicialObject.EilenbergMacLane.NormalizedMoore
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Homology of Eilenberg--MacLane simplicial objects

@stack 0197

The normalized Moore complex of `K(A, k)` is the single complex concentrated in degree `k`.
Combining this comparison with the canonical Dold--Kan homotopy equivalence computes the homology
of the alternating face map complex as well.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.DoldKan Abelian.DoldKan HomologicalComplex
open scoped Simplicial DoldKan

noncomputable section

universe v u

namespace CategoryTheory.SimplicialObject.eilenbergMacLane

variable {A : Type u} [Category.{v} A] [Abelian A]

namespace homology

/-- For fixed Eilenberg--MacLane degree `k` and homological degree `i`, the homology of the
alternating face map complex is a functor of the coefficient object. -/
@[stacks 0197 "Eilenberg-MacLane alternating-face homology functor"]
noncomputable abbrev functor (k i : ℕ) : A ⥤ A :=
  eilenbergMacLane.functor k ⋙ AlgebraicTopology.alternatingFaceMapComplex A ⋙
    HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) i

/-- Degree-`k` homology of the alternating face map complex of `K(B, k)` is canonically
isomorphic to `B`. -/
@[stacks 0197 "homology of an Eilenberg-MacLane object"]
noncomputable def objIso (B : A) (k : ℕ) :
    (functor (A := A) k k).obj B ≅ B :=
  ((AlgebraicTopology.DoldKan.mooreEquiv
      (A := A) (Y := eilenbergMacLane B k)).toHomologyIso k).symm ≪≫
    (homologyFunctor A (ComplexShape.down ℕ) k).mapIso
      ((normalizedMoore.iso (A := A) k).app B) ≪≫
    singleObjHomologySelfIso (ComplexShape.down ℕ) k B

end homology

end CategoryTheory.SimplicialObject.eilenbergMacLane
