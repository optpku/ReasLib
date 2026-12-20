/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.CommSq
public import Mathlib.CategoryTheory.Sites.Sheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Square

/-!
# `f`-maps of sheaves of sets on small étale sites of algebraic spaces

An `f`-map is a family of maps of sections indexed by commutative squares of étale schemes over
`f`, compatible with restriction in both small étale sites.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- An `f`-map `φ : 𝒢 ⟶ ℱ` of sheaves of sets on the small étale sites of algebraic spaces
`X` and `Y` is a family of maps `𝒢(V) ⟶ ℱ(U)` indexed by commutative squares of schemes étale
over `f`, compatible with restriction along morphisms in `smallEtaleSite X` and
`smallEtaleSite Y`. -/
structure FMap {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (𝒢 : Sheaf (smallEtaleTopology Y) (Type (u + 1)))
    (ℱ : Sheaf (smallEtaleTopology X) (Type (u + 1))) where
  /-- The component `𝒢(V) ⟶ ℱ(U)` attached to an `f`-square. -/
  app (sq : EtaleSquare f) : 𝒢.obj.obj (op sq.right) ⟶ ℱ.obj.obj (op sq.left)
  /-- Restriction in both étale sites is compatible with the components of the family. -/
  naturality {sq sq' : EtaleSquare f} (i : sq'.left ⟶ sq.left) (j : sq'.right ⟶ sq.right)
      (hij : i.left ≫ sq.map = sq'.map ≫ j.left) :
    CommSq (𝒢.obj.map j.op) (app sq) (app sq') (ℱ.obj.map i.op)

namespace FMap

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y}
variable {𝒢 : Sheaf (smallEtaleTopology Y) (Type (u + 1))}
variable {ℱ : Sheaf (smallEtaleTopology X) (Type (u + 1))}

/-- A family of section maps `𝒢(V) ⟶ ℱ(U)` on commutative geometric squares, compatible
with restriction in both charts, determines an `f`-map. -/
def ofApp
    (component : ∀ (U : smallEtaleSite X) (V : smallEtaleSite Y) (g : U.left ⟶ V.left)
      (w : U.hom ≫ f = ofOverMap g ≫ V.hom),
      𝒢.obj.obj (op V) ⟶ ℱ.obj.obj (op U))
    (h_naturality : ∀ {U U' : smallEtaleSite X} {V V' : smallEtaleSite Y}
      (g : U.left ⟶ V.left) (g' : U'.left ⟶ V'.left)
      (w : U.hom ≫ f = ofOverMap g ≫ V.hom)
      (w' : U'.hom ≫ f = ofOverMap g' ≫ V'.hom)
      (i : U' ⟶ U) (j : V' ⟶ V) (hij : i.left ≫ g = g' ≫ j.left),
      CommSq (𝒢.obj.map j.op) (component U V g w) (component U' V' g' w')
        (ℱ.obj.map i.op)) :
    FMap f 𝒢 ℱ where
  app sq := component sq.left sq.right sq.map sq.w
  naturality {sq sq'} i j hij :=
    h_naturality sq.map sq'.map sq.w sq'.w i j hij

end FMap

end AlgebraicGeometry.AlgebraicSpace
