/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.LowerShriek.Compactification.Associativity
import StacksCheckRecall

/-!
# Associativity of derived étale lower shriek composition

Lemma 63.9.3: for separated finite-type morphisms of quasi-compact
quasi-separated schemes, the Lemma 63.9.2 composition identifications form a
commutative square `Rh_! ∘ Rg_! ∘ Rf_! ⇉ R(h ∘ g ∘ f)_!`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Compactification
open AlgebraicGeometry.Scheme.Etale.etaleDerivedLowerShriek

universe u v

/- Lemma 63.9.3: Let `f : X ⟶ Y`, `g : Y ⟶ Z`, `h : Z ⟶ T` be separated
morphisms of finite type of quasi-compact and quasi-separated schemes. Then
the diagram of isomorphisms of Lemma 63.9.2 commutes. -/

end
