/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Subspace
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Finite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Group
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation

/-!
# Finite open subgroupoids and splittings of groupoids in algebraic spaces

An open subspace `P ⊂ R` of the arrow space of a groupoid in algebraic spaces,
together with restricted identity, inverse, and composition maps through `P` and
finiteness of `s|_P` and `t|_P`, is a finite open subgroupoid on the same object
space. Pointwise fibre, stabilizer, and identity-arrow conditions distinguish
strong splittings, splittings, and quasi-splittings over a point `u ∈ |U|`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

/-- The open subspace `P ⊂ R` viewed as an object of `Over B` with the same
structure map as the arrow space. -/
def openOver {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)
    (P : OpenSubspace G.R.left) : Over B :=
  Over.mk (P.ι ≫ G.R.hom)

/-- The open immersion `P ⊂ R` as a morphism of objects over `B`. -/
def openInclusion {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)
    (P : OpenSubspace G.R.left) : openOver G P ⟶ G.R :=
  Over.homMk P.ι rfl

/-- The restriction `s|_P` of the source map to an open subspace of arrows. -/
def restrictSource {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)
    (P : OpenSubspace G.R.left) : openOver G P ⟶ G.U :=
  openInclusion G P ≫ G.s

/-- The restriction `t|_P` of the target map to an open subspace of arrows. -/
def restrictTarget {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)
    (P : OpenSubspace G.R.left) : openOver G P ⟶ G.U :=
  openInclusion G P ≫ G.t

/-- Comparison of composable pairs `P ×_{s,U,t} P → R ×_{s,U,t} R` induced by
`P ⊂ R`. -/
def restrictComposable {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) (P : OpenSubspace G.R.left) :
    pullback (restrictSource G P) (restrictTarget G P) ⟶ pullback G.s G.t :=
  pullback.map (restrictSource G P) (restrictTarget G P) G.s G.t
    (openInclusion G P) (openInclusion G P) (𝟙 G.U)
    (Category.comp_id _) (Category.comp_id _)

/-- An open subspace of arrows which is a wide subgroupoid with finite source and
target, on the same object space. -/
structure FiniteOpenSubgroupoid {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) where
  /-- The open subspace `P ⊂ R` of arrows. -/
  P : OpenSubspace G.R.left
  /-- The restricted identity-arrow map through `P`. -/
  e' : G.U ⟶ openOver G P
  /-- The restricted inverse-arrow map on `P`. -/
  i' : openOver G P ⟶ openOver G P
  /-- The restricted composition map on `P ×_{s,U,t} P`. -/
  c' : pullback (restrictSource G P) (restrictTarget G P) ⟶ openOver G P
  /-- The restricted identity factors the original identity through `P ⊂ R`. -/
  identity_factor : e' ≫ openInclusion G P = G.e
  /-- The restricted inverse factors the original inverse through `P ⊂ R`. -/
  inverse_factor : i' ≫ openInclusion G P = openInclusion G P ≫ G.i
  /-- The restricted composition factors the original composition through `P ⊂ R`. -/
  composition_factor : c' ≫ openInclusion G P = restrictComposable G P ≫ G.c
  /-- The restricted source `s|_P` is finite. -/
  finite_s : AlgebraicSpace.IsFinite (P.ι ≫ G.s.left)
  /-- The restricted target `t|_P` is finite. -/
  finite_t : AlgebraicSpace.IsFinite (P.ι ≫ G.t.left)

namespace FiniteOpenSubgroupoid

/-- Build a finite open subgroupoid from an open subspace of arrows, restricted
structure maps, factorization identities, and finiteness of source and target. -/
def of {S : Scheme.{u}} {B : AlgebraicSpace S} {G : GroupoidAlgebraicSpace B}
    (P : OpenSubspace G.R.left) (e' : G.U ⟶ openOver G P)
    (i' : openOver G P ⟶ openOver G P)
    (c' : pullback (restrictSource G P) (restrictTarget G P) ⟶ openOver G P)
    (identity_factor : e' ≫ openInclusion G P = G.e)
    (inverse_factor : i' ≫ openInclusion G P = openInclusion G P ≫ G.i)
    (composition_factor : c' ≫ openInclusion G P = restrictComposable G P ≫ G.c)
    (finite_s : AlgebraicSpace.IsFinite (P.ι ≫ G.s.left))
    (finite_t : AlgebraicSpace.IsFinite (P.ι ≫ G.t.left)) :
    FiniteOpenSubgroupoid G where
  P := P
  e' := e'
  i' := i'
  c' := c'
  identity_factor := identity_factor
  inverse_factor := inverse_factor
  composition_factor := composition_factor
  finite_s := finite_s
  finite_t := finite_t

end FiniteOpenSubgroupoid

namespace StrongSplitting

end StrongSplitting

namespace Splitting

end Splitting

namespace QuasiSplitting

end QuasiSplitting

end AlgebraicGeometry.GroupoidAlgebraicSpace
