/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.WeilCohomology.Classical.Point
import ReasLib.AlgebraicGeometry.Scheme.OverField.Point
import StacksCheckRecall

@[expose] public section

noncomputable section

universe u v x y

namespace WeilCohomology

open AlgebraicGeometry CategoryTheory

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {F : Type v} [Field F] [CharZero F]
variable {dimension : SchemeOverField k → ℕ}
variable {product : SchemeOverField k → SchemeOverField k → SchemeOverField k}
variable {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
variable {H : SchemeOverField k → Type x} {CH : SchemeOverField k → Type y}
variable [∀ X, Ring (H X)] [∀ X, Algebra F (H X)] [∀ X, CommRing (CH X)]
variable {Hgrade : ∀ X, ℤ → Submodule F (H X)}
variable {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)}
variable [∀ X, GradedAlgebra (Hgrade X)] [∀ X, GradedAlgebra (CHgrade X)]
variable {cyclePullback : ∀ {X Y : SchemeOverField k},
  (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
variable {cyclePushforward : ∀ {X Y : SchemeOverField k}, (X ⟶ Y) → CH X →+ CH Y}

/- Lemma 45.9.4 (1): cohomology of `Spec(k)` vanishes outside degree zero. -/

/- Lemma 45.9.4 (2): the canonical algebra equivalence from `F` to
degree-zero cohomology of `Spec(k)` is unique. -/

/- Lemma 45.9.4 (3): the cycle class of the fundamental class of `Spec(k)` is one. -/

/- Lemma 45.9.4 (4): integration on `Spec(k)` sends one to one. -/

end WeilCohomology
