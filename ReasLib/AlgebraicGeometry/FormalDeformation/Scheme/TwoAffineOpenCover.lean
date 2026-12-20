/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.TwoAffineOpenCover
public import ReasLib.AlgebraicGeometry.FormalDeformation.Scheme
public import ReasLib.AlgebraicGeometry.FormalDeformation.FlatAlgebra
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections

/-!
# Deformation categories of a two-chart affine cover

Structure morphisms of the open subschemes over `k`, and the named deformation
categories of the scheme, its affine opens, and the section rings.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover

variable (Λ k : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

variable {X : Scheme.{u}}

/-- The structure morphism of `U₁` over `k`. -/
abbrev structureHom₁ (c : TwoAffineOpenCover X)
    (hX : X ⟶ Spec (CommRingCat.of (ArtinianLocalAlgCat.residue Λ k).carrier)) :
    c.U₁.toScheme ⟶ Spec (CommRingCat.of (ArtinianLocalAlgCat.residue Λ k).carrier) :=
  c.U₁.ι ≫ hX

/-- The structure morphism of `U₂` over `k`. -/
abbrev structureHom₂ (c : TwoAffineOpenCover X)
    (hX : X ⟶ Spec (CommRingCat.of (ArtinianLocalAlgCat.residue Λ k).carrier)) :
    c.U₂.toScheme ⟶ Spec (CommRingCat.of (ArtinianLocalAlgCat.residue Λ k).carrier) :=
  c.U₂.ι ≫ hX

/-- The structure morphism of `U₁ ⊓ U₂` over `k`. -/
abbrev structureHomInf (c : TwoAffineOpenCover X)
    (hX : X ⟶ Spec (CommRingCat.of (ArtinianLocalAlgCat.residue Λ k).carrier)) :
    (c.U₁ ⊓ c.U₂).toScheme ⟶
      Spec (CommRingCat.of (ArtinianLocalAlgCat.residue Λ k).carrier) :=
  (c.U₁ ⊓ c.U₂).ι ≫ hX

/-- The canonical `k`-algebra structure on `Γ(X, U₁)` induced by `hX`. -/
abbrev algebraRing₁ (c : TwoAffineOpenCover X)
    (hX : X ⟶ Spec (CommRingCat.of (ArtinianLocalAlgCat.residue Λ k).carrier)) :
    Algebra k Γ(X, c.U₁) :=
  hX.sectionsAlgebraOverSpec c.U₁

/-- The canonical `k`-algebra structure on `Γ(X, U₂)` induced by `hX`. -/
abbrev algebraRing₂ (c : TwoAffineOpenCover X)
    (hX : X ⟶ Spec (CommRingCat.of (ArtinianLocalAlgCat.residue Λ k).carrier)) :
    Algebra k Γ(X, c.U₂) :=
  hX.sectionsAlgebraOverSpec c.U₂

/-- The canonical `k`-algebra structure on `Γ(X, U₁ ⊓ U₂)` induced by `hX`. -/
abbrev algebraRingInf (c : TwoAffineOpenCover X)
    (hX : X ⟶ Spec (CommRingCat.of (ArtinianLocalAlgCat.residue Λ k).carrier)) :
    Algebra k Γ(X, c.U₁ ⊓ c.U₂) :=
  hX.sectionsAlgebraOverSpec (c.U₁ ⊓ c.U₂)

end AlgebraicGeometry.Scheme.TwoAffineOpenCover
