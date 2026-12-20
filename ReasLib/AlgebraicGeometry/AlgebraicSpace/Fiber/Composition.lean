/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points

/-!
# Canonical maps between fibres of composable algebraic-space morphisms

The fibre of a composite over a field-valued point maps canonically to the
fibre of the second morphism over that point, preserving both projections.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The canonical morphism from the fibre of `f ≫ g` over a field-valued point
`p` of `Z` to the fibre of `g` over `p`. -/
noncomputable def compFiberToBaseFiber {S : Scheme.{u}} {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) (p : FieldValuedPoint Z) :
    pullbackAlongScheme (f ≫ g) p.hom ⟶ pullbackAlongScheme g p.hom :=
  (pullbackAlongScheme.isPullback g p.hom).lift
    (pullbackAlongScheme.fst (f ≫ g) p.hom ≫ f)
    (pullbackAlongScheme.snd (f ≫ g) p.hom)
    (Eq.trans
      (@Category.assoc (AlgebraicSpace S) _ _ _ _ _
        (pullbackAlongScheme.fst (f ≫ g) p.hom) f g)
      (pullbackAlongScheme.fst_comp (f ≫ g) p.hom))

/-- The composite-fibre map sends the projection to `Y` to the original map `f`. -/
theorem compFiberToBaseFiber_fst {S : Scheme.{u}} {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) (p : FieldValuedPoint Z) :
    compFiberToBaseFiber f g p ≫ pullbackAlongScheme.fst g p.hom =
      pullbackAlongScheme.fst (f ≫ g) p.hom ≫ f := by
  unfold compFiberToBaseFiber
  exact (pullbackAlongScheme.isPullback g p.hom).lift_fst _ _ _

/-- The composite-fibre map preserves the projection to `Spec(k)`. -/
theorem compFiberToBaseFiber_snd {S : Scheme.{u}} {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) (p : FieldValuedPoint Z) :
    compFiberToBaseFiber f g p ≫ pullbackAlongScheme.snd g p.hom =
      pullbackAlongScheme.snd (f ≫ g) p.hom := by
  unfold compFiberToBaseFiber
  exact (pullbackAlongScheme.isPullback g p.hom).lift_snd _ _ _

end AlgebraicGeometry.AlgebraicSpace
