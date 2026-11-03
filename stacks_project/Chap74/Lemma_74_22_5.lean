/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.DescentData.Coproduct
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory

universe u v

/- Lemma 74.22.5: for a scheme `S` and a small family `f i : Xᵢ i ⟶ X` of morphisms of
algebraic spaces over `S`, descent data relative to the family are canonically equivalent to
descent data relative to `Y ⟶ X` with `Y = coproduct Xᵢ`, via `V = coproduct` of the component
spaces `Vᵢ` and `φ = coproduct` of the pairwise comparisons `φᵢⱼ`. -/

open AlgebraicGeometry.AlgebraicSpace AlgebraicGeometry.AlgebraicSpace.DescentData

variable {I : Type v} [Small.{u} I] {S : Scheme.{u}} {X : AlgebraicSpace S}
variable (Xᵢ : I → AlgebraicSpace S) (f : ∀ i, Xᵢ i ⟶ X)

