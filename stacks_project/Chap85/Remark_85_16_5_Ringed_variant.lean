/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Simplicial
public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Simplicial.Module
import StacksCheckRecall

open CategoryTheory CategoryTheory.Limits Opposite
open scoped SemiRepresentableFamily Simplicial

noncomputable section

universe ι u v w z

open SemiRepresentableFamily
  (OverSite     overMap)
open RingedSite.Localization

/- Remark 85.16.5 (Ringed variant) (1): the total ringed site with structure sheaf
`O = a⁻¹ O_C`. -/

section RingedMorphisms

variable [UnivLE.{max ι u v, w}]

variable (n : SimplexCategory) {m : SimplexCategory} (φ : m ⟶ n)

/- Remark 85.16.5 (Ringed variant) (2): the total augmentation to the ambient
ringed topos. -/

/- Remark 85.16.5 (Ringed variant) (3): the degree augmentations to the ambient
ringed topos. -/

/- Remark 85.16.5 (Ringed variant) (6): the total and degree augmentations are flat. -/

/- Remark 85.16.5 (Ringed variant) (7): the morphism induced by a simplex operator
is flat. Its exact module adjunction is checked below. -/

/- Remark 85.16.5 (Ringed variant) (8): the fiber inclusion is flat. Its exact
module adjunction is checked below. -/

end RingedMorphisms

/- Remark 85.16.5 (Ringed variant) (4): total module lower shriek is left adjoint
to inverse image. It is not asserted exact. -/

section DegreeModules

variable [UnivLE.{max ι v, z}]

variable (n : SimplexCategory)

/- Remark 85.16.5 (Ringed variant) (5): the degree lower-shriek functor is exact
and left adjoint to degree inverse image. -/

end DegreeModules

section OperatorModules

variable [UnivLE.{max ι v, z}]
variable {m n : SimplexCategory} (φ : m ⟶ n)

end OperatorModules

section FiberModules

variable (n : SimplexCategory)

variable [UnivLE.{max ι u v, w}] [UnivLE.{max ι v, z}]

end FiberModules
