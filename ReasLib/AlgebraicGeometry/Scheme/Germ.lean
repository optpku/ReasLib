/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Restrict

/-!
# Scheme germs and representatives of their morphisms

A scheme germ is a scheme together with a distinguished point. A morphism
representative is defined on an open neighborhood of the source point and sends
that point to the distinguished point of the target. Two representatives are
equivalent if they agree on a common smaller open neighborhood of the source
point.

To compose representatives, restrict the first map to the inverse image of the
second representative's domain and then compose the restricted maps.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme

/-- A scheme germ consists of a scheme together with a distinguished point. -/
def Germ := Σ X : Scheme.{u}, X

namespace Germ

/-- The underlying scheme of a scheme germ. -/
def scheme (X : Germ) : Scheme.{u} :=
  X.1

/-- The distinguished point of a scheme germ. -/
def point (X : Germ) : X.scheme :=
  X.2

/-- Construct a germ from a scheme and one of its points. -/
def of (X : Scheme.{u}) (x : X) : Germ :=
  ⟨X, x⟩

/-- The distinguished point, viewed as a point of an open neighborhood. -/
def pointIn (X : Germ) (U : X.scheme.Opens) (hx : X.point ∈ U) : U.toScheme :=
  ⟨X.point, hx⟩

namespace Hom

/-- A representative of a morphism of scheme germs, defined on an open neighborhood of the
source point and preserving the distinguished points. -/
structure Representative (X Y : Germ) where
  /-- The open neighborhood on which the representative is defined. -/
  neighborhood : X.scheme.Opens
  /-- The source point belongs to the representative's neighborhood. -/
  mem_neighborhood : X.point ∈ neighborhood
  /-- The scheme morphism defined on the neighborhood. -/
  hom : neighborhood.toScheme ⟶ Y.scheme
  /-- The representative sends the source point to the target point. -/
  map_point : hom (X.pointIn neighborhood mem_neighborhood) = Y.point

namespace Representative

/-- Construct a representative from a neighborhood, a scheme morphism on it, and the pointed
compatibility equation. -/
def of {X Y : Germ} (U : X.scheme.Opens) (hx : X.point ∈ U)
    (f : U.toScheme ⟶ Y.scheme) (hf : f (X.pointIn U hx) = Y.point) :
    Representative X Y :=
  ⟨U, hx, f, hf⟩

/-- Two representatives are equivalent when their restrictions agree on a common smaller open
neighborhood of the source point. -/
def Equivalent {X Y : Germ} (f g : Representative X Y) : Prop :=
  ∃ (W : X.scheme.Opens) (_ : X.point ∈ W)
    (hWf : W ≤ f.neighborhood) (hWg : W ≤ g.neighborhood),
      X.scheme.homOfLE hWf ≫ f.hom = X.scheme.homOfLE hWg ≫ g.hom

end Representative
end Hom

namespace Hom

namespace Representative

/-- The open neighborhood on which two representatives may be composed. -/
def compNeighborhood {X Y Z : Germ} (f : Representative X Y) (g : Representative Y Z) :
    X.scheme.Opens :=
  f.neighborhood.ι ''ᵁ (f.hom ⁻¹ᵁ g.neighborhood)

/-- The scheme morphism obtained by restricting the first representative to the preimage of the
second neighborhood and then composing with the second representative. -/
def compMap {X Y Z : Germ} (f : Representative X Y) (g : Representative Y Z) :
    (compNeighborhood f g).toScheme ⟶ Z.scheme :=
  (f.neighborhood.ι.isoImage (f.hom ⁻¹ᵁ g.neighborhood)).inv ≫
    (f.hom ∣_ g.neighborhood) ≫ g.hom

end Representative

end Hom
end Germ
end AlgebraicGeometry.Scheme
