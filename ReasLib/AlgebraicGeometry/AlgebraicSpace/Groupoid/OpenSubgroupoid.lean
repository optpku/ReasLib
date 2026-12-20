/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Splitting
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.LocallyOfFinitePresentation

/-!
# Open wide subgroupoids in algebraic spaces

An open arrow subspace closed under identities, inversion, and composition defines
a groupoid on the original object space and a canonical wide inclusion.
-/

@[expose] public section

set_option backward.privateInPublic true

open CategoryTheory AlgebraicGeometry Limits AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

/-- An open subspace `P ⊂ R` of arrows of a groupoid in algebraic spaces, together
with restricted identity, inverse, and composition maps through `P`, forming a
wide subgroupoid on the same object space. -/
structure OpenSubgroupoid {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) where
  /-- The open subspace `P ⊂ R` of arrows. -/
  P : OpenSubspace G.R.left
  /-- The restricted identity-arrow map through `P`. -/
  e' : G.U ⟶ openOver G P
  /-- The restricted inverse-arrow map on `P`. -/
  i' : openOver G P ⟶ openOver G P
  /-- The restricted composition map on `P ×_{s, U, t} P`. -/
  c' : Limits.pullback (restrictSource G P)
      (restrictTarget G P) ⟶ openOver G P
  /-- The restricted identity factors the original identity through `P ⊂ R`. -/
  identity_factor : e' ≫ openInclusion G P = G.e
  /-- The restricted inverse factors the original inverse through `P ⊂ R`. -/
  inverse_factor :
    i' ≫ openInclusion G P = openInclusion G P ≫ G.i
  /-- The restricted composition factors the original composition through `P ⊂ R`. -/
  composition_factor :
    c' ≫ openInclusion G P =
      restrictComposable G P ≫ G.c

namespace OpenSubgroupoid

/-- Build an open subgroupoid from an open subspace of arrows, restricted
structure maps, and the three factorization identities. -/
def of {S : Scheme.{u}} {B : AlgebraicSpace S} {G : GroupoidAlgebraicSpace B}
    (P : OpenSubspace G.R.left) (e' : G.U ⟶ openOver G P)
    (i' : openOver G P ⟶ openOver G P)
    (c' : Limits.pullback (restrictSource G P) (restrictTarget G P) ⟶ openOver G P)
    (identity_factor : e' ≫ openInclusion G P = G.e)
    (inverse_factor : i' ≫ openInclusion G P = openInclusion G P ≫ G.i)
    (composition_factor : c' ≫ openInclusion G P = restrictComposable G P ≫ G.c) :
    OpenSubgroupoid G where
  P := P
  e' := e'
  i' := i'
  c' := c'
  identity_factor := identity_factor
  inverse_factor := inverse_factor
  composition_factor := composition_factor

end OpenSubgroupoid

end AlgebraicGeometry.GroupoidAlgebraicSpace
