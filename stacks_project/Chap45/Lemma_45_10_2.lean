/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap45.Lemma_45_10_1
public import stacks_project.Chap45.Lemma_45_10_2_DegreeZero
public import ReasLib.AlgebraicGeometry.WeilCohomology.SchemeClassical.DimensionZero
import StacksCheckRecall

@[expose] public section

noncomputable section

universe u v w x y z

namespace WeilCohomology.SchemeClassicalTheory

open AlgebraicGeometry CategoryTheory

variable {k : Type u} [Field k]
variable {F : Type v} [Field F] [CharZero F]
variable {TateLine : Type w} [AddCommGroup TateLine] [Module F TateLine]
variable {V : Type w} [Category.{z} V]
variable {dimension : V → ℕ} {product : V → V → V}
variable {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
variable {point : V} {H : V → Type x} {CH : V → Type y}
variable [∀ X, Ring (H X)] [∀ X, Algebra F (H X)] [∀ X, CommRing (CH X)]
variable {Hgrade : ∀ X, ℤ → Submodule F (H X)}
variable {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)}
variable [∀ X, GradedAlgebra (Hgrade X)] [∀ X, GradedAlgebra (CHgrade X)]
variable {cyclePullback : ∀ {X Y : V},
  (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
variable {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}

/- Lemma 45.10.2: zero-dimensional scheme-classical Weil cohomology conclusions. -/

/- Lemma 45.10.2 (2): degree-zero cohomology is finite separable. -/

/- Lemma 45.10.2 (3): the degree-zero finrank equals scheme degree. -/

/- Lemma 45.10.2 (4): integration equals the algebra trace. -/

/- Pointwise companion for the trace identity. -/

/- Lemma 45.10.2 (5): the fundamental cycle class is one. -/

/- Lemma 45.10.2 (6): integrating the fundamental class gives scheme degree. -/

end WeilCohomology.SchemeClassicalTheory
