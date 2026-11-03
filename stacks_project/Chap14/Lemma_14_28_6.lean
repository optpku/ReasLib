/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.Homotopy
import StacksCheckRecall

/-!
@stack 01A0

# Source-facing bridge for Lemma 14.28.6

The alternating and normalized cochain functors carry product-free cosimplicial homotopies to
chain homotopies; the reusable statements are owned by their neutral ReasLib leaves.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicTopology

noncomputable section

universe u v

namespace CategoryTheory.CosimplicialObject

section Alternating

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasFiniteBiproducts A]
variable {U V : CosimplicialObject A} {a b : U ⟶ V}

/- Lemma 14.28.6 (1), directed companion: a chosen product-free homotopy gives a chosen
homotopy on alternating cochains. -/

/- Lemma 14.28.6 (1): homotopic cosimplicial maps induce homotopic maps on alternating
cochains. The tagged source-facing form uses the cotensor relation; the preceding DeltaOne form
is the assumption-minimal generalization. -/

end Alternating

section Normalized

variable {A : Type u} [Category.{v} A] [Abelian A]
variable {U V : CosimplicialObject A} {a b : U ⟶ V}

/- Lemma 14.28.6 (2), directed companion: a chosen product-free homotopy gives a chosen
homotopy on normalized cochains. -/

/- Lemma 14.28.6 (2): homotopic cosimplicial maps induce homotopic maps on normalized
cochains. -/

end Normalized

section Canonical

variable {A : Type u} [Category.{v} A] [Abelian A]
variable {U V : CosimplicialObject A} {a b : U ⟶ V}

/- Lemma 14.28.6: the canonical image quotient is the reusable normalized cochain target. -/

/- Lemma 14.28.6: homotopic maps land in the canonical normalized image homotopy relation. -/

/- The cotensor-valued source relation has the same canonical normalized-cochain image. -/

/- The canonical normalized image functor maps the whole product-free homotopy relation. -/

end Canonical

end CategoryTheory.CosimplicialObject
