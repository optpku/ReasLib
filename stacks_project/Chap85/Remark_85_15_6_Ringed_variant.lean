/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Family
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.SemiRepresentableFamily

universe ι u v w z

/- Remark 85.15.6 (Ringed variant) (1): the family localization has the
restricted structure sheaf. -/

/- Remark 85.15.6 (Ringed variant) (2): module sheaves decompose as the
product of the module categories of the component slices. -/

section AmbientTopos

variable [UnivLE.{max ι u v, w}]

/- Remark 85.15.6 (Ringed variant) (3): the ambient localization is a
morphism of ringed topoi. -/

end AmbientTopos

section RelocalizationTopos

variable [UnivLE.{max ι u v, w}]

/- Remark 85.15.6 (Ringed variant) (4): a family morphism induces a
morphism of the corresponding ringed topoi. -/

end RelocalizationTopos

section AmbientExtension

variable [UnivLE.{max ι v, z}] [UnivLE.{v, z}]

/- Remark 85.15.6 (Ringed variant) (5): ambient restriction has an
exact left adjoint, with extension computed by the sum of the slice extensions. -/

end AmbientExtension

section RelocalizationExtension

variable [UnivLE.{max ι v, z}]

/- Remark 85.15.6 (Ringed variant) (6): relocalization restriction has
an exact left adjoint. -/

end RelocalizationExtension

/- Remark 85.15.6 (Ringed variant) (7): ambient and relocalization
restriction are exact, so both ringed-topos morphisms are flat. -/

