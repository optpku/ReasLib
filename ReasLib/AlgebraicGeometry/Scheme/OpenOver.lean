/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Restrict

/-!
# Open subschemes over a fixed base

An open subscheme inherits the map of its ambient scheme to the base.
This construction gives restriction maps for sheaves and relative Proj, and
the pieces of a coproduct, including the empty piece. The emptiness lemmas
are activated as instances only in the modules that use them.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

/-- The object of `Over S` obtained by restricting a scheme over `S` to a Zariski open. -/
abbrev openOver {S : Scheme.{u}} (T : Over S) (V : T.left.Opens) : Over S :=
  Over.mk (V.ι ≫ T.hom)

/-- The structure morphism of `openOver T V` is the open immersion followed by `T.hom`. -/
theorem openOver_hom {S : Scheme.{u}} (T : Over S) (V : T.left.Opens) :
    (openOver T V).hom = V.ι ≫ T.hom :=
  rfl

/-- The open immersion `openOver T V ⟶ T` in `Over S`. -/
def openOverι {S : Scheme.{u}} (T : Over S) (V : T.left.Opens) :
    openOver T V ⟶ T :=
  Over.homMk V.ι rfl

/-- The left component of `openOverι T V` is the open immersion of `V`. -/
theorem openOverι_left {S : Scheme.{u}} (T : Over S) (V : T.left.Opens) :
    (openOverι T V).left = V.ι :=
  rfl

/-- The underlying scheme of `openOver T V` is the open subscheme `V`. -/
theorem openOver_left {S : Scheme.{u}} (T : Over S) (V : T.left.Opens) :
    (openOver T V).left = V.toScheme :=
  rfl

/-- The morphism of test schemes over `S` induced by an inclusion of Zariski opens. -/
def openOverιLE {S : Scheme.{u}} (T : Over S) {V W : T.left.Opens} (hle : V ≤ W) :
    openOver T V ⟶ openOver T W :=
  Over.homMk (T.left.homOfLE hle) (by
    change T.left.homOfLE hle ≫ (W.ι ≫ T.hom) = V.ι ≫ T.hom
    rw [← Category.assoc, Scheme.homOfLE_ι])

/-- `openOverιLE` is `T.left.homOfLE` as a morphism over `S`. -/
theorem openOverιLE_left {S : Scheme.{u}} (T : Over S) {V W : T.left.Opens}
    (hle : V ≤ W) :
    (openOverιLE T hle).left = T.left.homOfLE hle :=
  rfl

/-- The canonical morphism from an open subset to its ambient scheme is an
open immersion. -/
theorem openOverι_isOpenImmersion (T : Over S) (U : T.left.Opens) :
    IsOpenImmersion (openOverι T U).left := by
  change IsOpenImmersion U.ι
  infer_instance

/-- The empty piece of a test scheme, as an object of `Over S`. -/
abbrev emptyPieceOver {S : Scheme.{u}} (T : Over S) : Over S :=
  openOver T ⊥

/-- The empty open subscheme of a scheme is an empty scheme. -/
theorem isEmptyBotOpen {X : Scheme.{u}} : IsEmpty (⊥ : X.Opens).toScheme :=
  inferInstanceAs (IsEmpty (∅ : Set X))

/-- The empty open of a test scheme over `S` is an empty object of `Over S`. -/
theorem isEmptyBotOpenOver {S : Scheme.{u}} (T : Over S) :
    IsEmpty (Over.mk ((⊥ : T.left.Opens).ι ≫ T.hom)).left :=
  isEmptyBotOpen

/-- The unique morphism in `Over S` out of an empty test scheme. -/
def emptyOverHom {S : Scheme.{u}} (T U : Over S) [IsEmpty T.left] : T ⟶ U :=
  Over.homMk (isInitialOfIsEmpty.to U.left)
    (isInitialOfIsEmpty.hom_ext (isInitialOfIsEmpty.to U.left ≫ U.hom) T.hom)

end AlgebraicGeometry.Scheme
