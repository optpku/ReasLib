/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Quasicoherent.EndomorphismTensor
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open CategoryTheory
open SheafOfModules.RingedSite
open SheafOfModules.RingedSite.TensorWithObject

noncomputable section

universe u

/- Lemma 75.17.1: for a scheme `S` and an algebraic space `X` over `S`, if `K` is a complex of
𝒪_X-modules whose cohomology sheaves are quasi-coherent and `(E, d)` is its endomorphism DGA,
then the derived tensor functor `- ⊗_E^L K : D(E, d) ⟶ D(𝒪_X)` of Differential Graded Algebra
Lemma 22.35.3 has image contained in `D_QCoh(𝒪_X)`. -/

