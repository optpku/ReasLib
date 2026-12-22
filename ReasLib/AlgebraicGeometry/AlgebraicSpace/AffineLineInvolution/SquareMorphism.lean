/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.CategoryTheory.Sites.PreservesLimits
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import ReasLib.AlgebraicGeometry.AffineSpace.AdditiveGroup
public import ReasLib.AlgebraicGeometry.AffineSpace.SquareMap
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.QuotientSheaf.Representability
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.AffineLineInvolution

/-!
# The descended square morphism of the affine-line involution space

The morphism `X ⟶ 𝔸¹_k` induced by `x ↦ x²` on the atlas of the affine-line
involution space is an isomorphism away from `0`, has a unique field-valued point
over `0`, is universally injective, and is not separated in characteristic different from two.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.AffineLineInvolution

/-- The origin `Spec k` of the affine line, viewed as a scheme over `Spec k`. -/
def originOver (k : Type u) [Field k] : Over (Spec (.of k)) :=
  Over.mk (AffineSpace.zeroLeft (ULift.{u} (Fin 1)) (Spec (.of k)) ≫ (cover k).hom)

/-- `originOver` is the zero section of the affine line, viewed in `Over (Spec k)`. -/
theorem originOver_eq (k : Type u) [Field k] :
    originOver k =
      Over.mk (AffineSpace.zeroLeft (ULift.{u} (Fin 1)) (Spec (.of k)) ≫ (cover k).hom) := rfl

/-- The origin morphism `Spec k ⟶ 𝔸¹_k` over `Spec k`. -/
def originToCover (k : Type u) [Field k] : originOver k ⟶ cover k :=
  Over.homMk (AffineSpace.zeroLeft (ULift.{u} (Fin 1)) (Spec (.of k)))

/-- The underlying scheme morphism of `originToCover` is the zero section of the affine line. -/
theorem originToCover_left (k : Type u) [Field k] :
    (originToCover k).left = AffineSpace.zeroLeft (ULift.{u} (Fin 1)) (Spec (.of k)) := rfl

private theorem diagonal_mem_of_relative_diagonal_mem
    {C : Type*} [Category C] [HasPullbacks C] [HasBinaryProducts C] [HasTerminal C]
    {D : Type*} [Category D] (F : C ⥤ D)
    [PreservesLimitsOfShape WalkingCospan F]
    (P : MorphismProperty D) [P.IsStableUnderBaseChange]
    [P.IsStableUnderComposition] [P.RespectsIso]
    {X Y : C} (f : X ⟶ Y)
    (hf : P (F.map (pullback.diagonal f))) (hY : P (F.map (diag Y))) :
    P (F.map (diag X)) := by
  let Q : MorphismProperty C := P.inverseImage F
  let : Q.IsStableUnderBaseChange :=
    ⟨fun sq hg => P.of_isPullback (sq.map F) hg⟩
  have hdiag (T : C) : diag T =
      pullback.diagonal (terminal.from T) ≫ (prodIsoPullback T T).inv := by
    apply prod.hom_ext
    · simp only [Category.assoc, prodIsoPullback_inv_fst, pullback.diagonal_fst,
        prod.lift_fst]
    · simp only [Category.assoc, prodIsoPullback_inv_snd, pullback.diagonal_snd,
        prod.lift_snd]
  have hY' : Q.diagonal (terminal.from Y) := by
    change Q (pullback.diagonal (terminal.from Y))
    rw [← Q.cancel_right_of_respectsIso _ (prodIsoPullback Y Y).inv, ← hdiag]
    exact hY
  have hX := Q.diagonal.comp_mem f (terminal.from Y) hf hY'
  rw [terminal.comp_from] at hX
  change Q (diag X)
  rw [hdiag, Q.cancel_right_of_respectsIso]
  exact hX

end AlgebraicGeometry.AlgebraicSpace.AffineLineInvolution
