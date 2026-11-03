/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.InverseImage.Exact
public import ReasLib.CategoryTheory.Sites.SheafifiedRepresentable.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.InverseImage.Stalk
import StacksCheckRecall

/-!
# Lemma 66.19.9

Inverse image along `f_small` is exact on abelian sheaves and on sheaves of sets, sends
sheafified representables to sheafified representables of fibre products, and identifies
stalks at geometric points with stalks at the image geometric point.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.GeometricPoint

universe u

section ExactAb

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)

/- Lemma 66.19.9 (1): the functor `f_small⁻¹ : Ab(Y_étale) → Ab(X_étale)` is exact. -/

end ExactAb

section ExactType

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)

/- Lemma 66.19.9 (2): the functor `f_small⁻¹ : Sh(Y_étale) → Sh(X_étale)` is exact, i.e. it
commutes with finite limits and finite colimits, see Categories, Definition 4.23.1. -/

end ExactType

section Representable

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
variable (V : spacesEtaleSite Y)

/- Lemma 66.19.9 (3): for any étale morphism `V → Y` of algebraic spaces one has
`f_small⁻¹ h_V = h_{X ×_Y V}`, as sheaves on the étale sites of algebraic spaces, equivalently
on the small étale sites via Lemma 66.18.3. -/

end Representable

section Stalk

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
variable (xbar : GeometricPoint X)
variable (G : Sheaf (smallEtaleTopology Y) (Type (u + 1)))

/- Lemma 66.19.9 (4): there is a canonical identification `(f_small⁻¹ G)_x̄ ≅ G_ȳ` where
`ȳ = f ∘ x̄`. -/

end Stalk
