/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap45.Lemma_45_14_7_Theory
import StacksCheckRecall

@[expose] public section

noncomputable section

universe u v w x y z

open CategoryTheory
open scoped TensorProduct

namespace WeilCohomology

variable {k : Type u} [Field k]
variable {F : Type v} [Field F] [CharZero F]
variable {TateLine : Type x} [AddCommGroup TateLine] [Module F TateLine]
variable {V : Type w} [Category.{z} V]
variable {dimension : V → ℕ} {product : V → V → V}
variable {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
variable {point : V} {CH : V → Type y} [∀ X, CommRing (CH X)]
variable {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)} [∀ X, GradedAlgebra (CHgrade X)]
variable {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
variable {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}
variable {pointCycle : CHgrade point 0} {H Picard : V → Type x}
variable [∀ X, Ring (H X)] [∀ X, Algebra F (H X)] [∀ X, AddCommGroup (Picard X)]

/- Lemma 45.14.7 (1): data (D0), (D1), and (D2') satisfying axioms
(A1)–(A7) satisfy axiom (B)(a): exterior product is a Künneth isomorphism
/- 抽象层对角类 mixin：待 RL-2194 完成锚定后移除。 -/
for smooth-projective objects. -/

/- Lemma 45.14.7 (2): data (D0), (D1), and (D2') satisfying axioms
(A1)–(A7) satisfy axiom (B)(b): under the Künneth isomorphism, integration on a
product is the tensor product of the two zero-extended integration maps. -/

/- Lemma 45.14.7 (3): evaluating axiom (B)(b) on an exterior product gives the
product of the two zero-extended integrals. -/

/- The product-trace identity on the source's external dimension twists. -/

end WeilCohomology
