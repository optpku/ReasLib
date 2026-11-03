/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.CosimplicialObject.Homotopy.Equiv.QuasiIso
import StacksCheckRecall

/-!
@stack 0FKK

# Source-facing bridge for Lemma 14.28.7

Preservation of cosimplicial homotopy equivalences by alternating and normalized cochains is
owned by the corresponding neutral ReasLib leaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicTopology

noncomputable section

universe u v

namespace CategoryTheory.CosimplicialObject

section Alternating

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasFiniteBiproducts A]
variable {U V : CosimplicialObject A} {a : U ⟶ V}
variable (ha : IsHomotopyEquivalence a) (e : HomotopyEquiv U V)

/- Lemma 14.28.7 (1): alternating cochains preserve cosimplicial homotopy equivalences. The
canonical ReasLib predicate is product-free, and the next bridge identifies it with the source
cotensor criterion under the additive hypotheses. -/

/- The canonical owner also exposes preservation as an assumption-minimal inclusion of
morphism properties. -/

/- The structured companion retains the chosen product-free homotopy inverse. -/

section QuasiIso

variable [CategoryWithHomology A]

/- Canonical quasi-isomorphism consequence at the weaker category-with-homology layer. -/

end QuasiIso

end Alternating

section Normalized

variable {A : Type u} [Category.{v} A] [Abelian A]
variable {U V : CosimplicialObject A} {a : U ⟶ V}
variable (ha : IsHomotopyEquivalence a) (e : HomotopyEquiv U V)

/- Lemma 14.28.7 (2): normalized cochains preserve cosimplicial homotopy equivalences. -/

/- The canonical owner also exposes preservation as an inclusion of morphism properties. -/

/- The structured companion retains the chosen product-free homotopy inverse. -/

/- Canonical quasi-isomorphism consequence for normalized cochains. -/

end Normalized

section Canonical

variable {A : Type u} [Category.{v} A] [Abelian A]
variable {U V : CosimplicialObject A} (e : HomotopyEquiv U V)
variable {a : U ⟶ V}

/- Lemma 14.28.7: the canonical image quotient is the reusable normalized cochain target. -/

/- The structured companion retains the chosen inverse on the canonical normalized image. -/

/- Canonical normalized image homotopy equivalences are quasi-isomorphisms. -/

/- The pointwise property form is available without constructing a structured witness. -/

end Canonical

end CategoryTheory.CosimplicialObject
