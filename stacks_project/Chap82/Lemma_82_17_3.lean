/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Invertible.Torsor.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Invertible.Torsor.Cycle
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Invertible.Torsor.HenselianLocalRing
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CycleGroup.FlatPullback.AssociatedCycle
import StacksCheckRecall

/-! # Lemma 82.17.3

The Laurent relative spectrum of an invertible module, its tautological frame,
base change, cycle pullback, and henselian local-ring comparisons.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules
open IsLocalRing TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

/- Lemma 82.17.3 (1): the Laurent relative-spectrum projection is surjective. -/

/- Lemma 82.17.3 (1): the projection is smooth. -/

/- Lemma 82.17.3 (1): the projection is affine. -/

/- Lemma 82.17.3 (1): the projection has relative dimension one. -/

/- Lemma 82.17.3 (2): the pullback of the line has its tautological trivialization. -/

section BaseChange

variable {Y : AlgebraicSpace S} (g : Y ⟶ X)

/- Lemma 82.17.3 (3): the relative spectrum commutes with arbitrary base change. -/

/- Lemma 82.17.3 (3): the actual tautological trivialization commutes with base change. -/

end BaseChange

section Cycles

variable {B : AlgebraicSpace S}  
variable  [QuasiSeparated f] [LocallyOfFiniteType f]
variable (δ : Points B → ℤ)  (k : ℤ)

/- Lemma 82.17.3 (4): flat pullback is injective on the integer-graded cycle groups. -/

variable (Z : ClosedSubspace X)

/- Lemma 82.17.3 (6): inverse image raises the closed-subspace dimension bound by at most one. -/

/- Lemma 82.17.3 (6): the inverse-image associated cycle equals flat pullback of the original cycle. -/

end Cycles

section Integral

variable (Z : ClosedSubspace X) 

/- Lemma 82.17.3 (5): inverse image of every integral closed subspace remains integral. -/

end Integral

section Henselian

variable [IsDecent X] (ξ : Points X) 

/- Lemma 82.17.3 (7): the canonical henselian ring map is flat at a generic fibre point. -/

/- Lemma 82.17.3 (7): the target maximal ideal is the extended source maximal ideal. -/

/- Lemma 82.17.3 (7): the actual henselian residue-field extension is purely transcendental. -/

/- Lemma 82.17.3 (7): the actual residue map identifies the target with a rational function field in one variable over the source. -/

/- Lemma 82.17.3 (7): the geometric residue-field transcendence degree is one. -/

end Henselian

end AlgebraicGeometry.AlgebraicSpace
