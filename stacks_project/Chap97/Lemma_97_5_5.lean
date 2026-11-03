/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable.LimitPreservingOnObjects
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Functor.Fiber
open AlgebraicGeometry.Groupoids.Hom
open FiberedCategoryOver.Groupoids
open FiberedCategoryOver.Groupoids.YonedaSlice
open AlgebraicSpace
open scoped Bicategory Cardinal

universe u

/- Lemma 97.5.5: Let `S` be a scheme. Let `κ = T.left.size` for some
`T : Over S`. Let `f : X ⟶ Y` be a 1-morphism of categories fibred in groupoids
over `(Sch/S)_fppf` such that `Y ⟶ (Sch/S)_fppf` is limit preserving on objects,
for an affine scheme `V` locally of finite presentation over `S` and
`y ∈ Ob(Y_V)` the fibre product `(Sch/V)_fppf ×_{y, Y} X` is representable by an
algebraic space of size `≤ κ`, and `X` and `Y` are stacks for the Zariski
topology. Then `f` is representable by algebraic spaces. -/

