/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Kernels
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ClosedImmersion.Complement
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.AbelianPullback

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {X Z : Scheme.{u}}

/-- The sheaf of sections on `X` supported on the image of a closed immersion. -/
noncomputable def sectionsWithSupportOn (i : Z ⟶ X) [IsClosedImmersion i] :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u} ⥤
      Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  kernel ((abelianAdjunction (closedImmersionComplement i).ι).unit)

/-- The canonical inclusion of sections with support into the ambient sheaf. -/
noncomputable def sectionsWithSupportOnι (i : Z ⟶ X) [IsClosedImmersion i] :
    sectionsWithSupportOn i ⟶ 𝟭 (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
  kernel.ι ((abelianAdjunction (closedImmersionComplement i).ι).unit)

/-- The sheaf of sections with support on a closed subscheme, viewed on that subscheme. -/
noncomputable def sectionsWithSupport (i : Z ⟶ X) [IsClosedImmersion i] :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u} ⥤
      Sheaf Z.smallEtaleTopology AddCommGrpCat.{u} :=
  sectionsWithSupportOn i ⋙ abelianInverseImage i

end AlgebraicGeometry.Scheme.Etale
