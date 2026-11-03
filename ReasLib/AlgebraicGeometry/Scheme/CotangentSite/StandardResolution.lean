/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import ReasLib.Algebra.Category.CommRingCat.PolynomialResolution.Construction
public import ReasLib.AlgebraicGeometry.Scheme.OverSpec
public import ReasLib.CategoryTheory.Endofunctor.ComonadResolution.Generators
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Bicategory
public import ReasLib.AlgebraicGeometry.Scheme.CotangentSite.AffineRealization
public import ReasLib.AlgebraicGeometry.Scheme.CotangentSite.Fibered

/-!
# Standard polynomial affine spaces in the fibre of `C_{X/Λ}`

For each open `U` of a `Λ`-scheme `X`, the standard polynomial resolution of
`O_X(U)` over `Λ` produces objects `A_{n,U} = Spec(P_{n,U})` of `C_{X/Λ}` lying
in the fibre over `U`, assembled into a functorial cosimplicial object.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite
open CategoryTheory.CommRingCat.Under.PolynomialResolution
open scoped AlgebraicGeometry Simplicial CategoryTheory.IteratedEndofunctor

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CotangentSite

/-- The ring of global sections `O_X(U)`. -/
abbrev sectionsRing (Λ : CommRingCat.{u}) (X : Scheme.{u}) [X.Over (Spec Λ)]
    (U : X.smallZariskiSite) : CommRingCat.{u} :=
  Γ(U.left, ⊤)

/-- The structure morphism `Λ ⟶ O_X(U)` induced by `U ⟶ Spec Λ`. -/
def sectionsHom (Λ : CommRingCat.{u}) (X : Scheme.{u}) [X.Over (Spec Λ)]
    (U : X.smallZariskiSite) : Λ ⟶ sectionsRing Λ X U :=
  homToSpecGlobalSectionsEquiv U.left Λ (U.hom ≫ (X ↘ Spec Λ))

/-- Restriction of sections along an open immersion `V ⟶ U` of the small Zariski site. -/
def sectionsRestrict (Λ : CommRingCat.{u}) (X : Scheme.{u}) [X.Over (Spec Λ)]
    {V U : X.smallZariskiSite} (f : V ⟶ U) :
    sectionsRing Λ X U ⟶ sectionsRing Λ X V :=
  f.left.appTop

/-- The algebra `O_X(U)` as an object of `Under Λ`. -/
def standardAlgebra (Λ : CommRingCat.{u}) (X : Scheme.{u}) [X.Over (Spec Λ)]
    (U : X.smallZariskiSite) : Under Λ :=
  Under.mk (sectionsHom Λ X U)

/-- The `n`-fold iterate of the free-algebra comonad applied to `O_X(U)`. -/
def standardIterate (Λ : CommRingCat.{u}) (X : Scheme.{u}) [X.Over (Spec Λ)]
    (n : ℕ) (U : X.smallZariskiSite) : Under Λ :=
  (CategoryTheory.Endofunctor.iterate (functor Λ) n).obj (standardAlgebra Λ X U)

/-- Generator type of the degree-`n` standard polynomial algebra `P_{n,U}`. -/
def standardVars (Λ : CommRingCat.{u}) (X : Scheme.{u}) [X.Over (Spec Λ)]
    (n : ℕ) (U : X.smallZariskiSite) : Type u :=
  (CommRingCat.Under.FreeAlgebra.carrier Λ).obj (standardIterate Λ X n U)

/-- The degree-`n` term of the standard resolution as an object of `Under Λ`. -/
def standardTerm (Λ : CommRingCat.{u}) (X : Scheme.{u}) [X.Over (Spec Λ)]
    (n : SimplexCategory) (U : X.smallZariskiSite) : Under Λ :=
  ((functor Λ) ⁺⦋n.len⦌).obj (standardAlgebra Λ X U)

/-- The iterated counit `P_{n,U} ⟶ O_X(U)` as a morphism of endofunctors. -/
def iterateCounit (Λ : CommRingCat.{u}) :
    (n : ℕ) → (functor Λ) ⁺⦋n⦌ ⟶ 𝟭 (Under Λ)
  | 0 => (Functor.leftUnitor (functor Λ)).hom ≫ counit Λ
  | k + 1 =>
      Functor.whiskerLeft ((functor Λ) ⁺⦋k⦌) (counit Λ) ≫
        (Functor.rightUnitor ((functor Λ) ⁺⦋k⦌)).hom ≫ iterateCounit Λ k

/-- The augmentation `P_{n,U} ⟶ O_X(U)` of the standard resolution, on the free-algebra
model. -/
def standardTermAugmentation (Λ : CommRingCat.{u}) (X : Scheme.{u}) [X.Over (Spec Λ)]
    (n : SimplexCategory) (U : X.smallZariskiSite) :
    standardTerm Λ X n U ⟶ standardAlgebra Λ X U :=
  (iterateCounit Λ n.len).app (standardAlgebra Λ X U)

/-- The MvPolynomial model of the degree-`n` standard term `P_{n,U}`. -/
def standardPolynomial (Λ : CommRingCat.{u}) (X : Scheme.{u}) [X.Over (Spec Λ)]
    (n : SimplexCategory) (U : X.smallZariskiSite) : Under Λ :=
  CommRingCat.Under.FreeAlgebra.polynomial Λ (standardVars Λ X n.len U)

end AlgebraicGeometry.Scheme.CotangentSite
