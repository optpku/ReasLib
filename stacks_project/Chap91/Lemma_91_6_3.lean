/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.FirstOrderThickening.SesFlat.Lift
public import ReasLib.AlgebraicGeometry.RingedSpace.FirstOrderThickening.SesFlat.Obstruction
import StacksCheckRecall

/-!
# Difference of `π^* F` and `h^* F'_2` versus the relative existence obstruction

In Situation 91.6.2, both `π^* F` and `h^* F'_2` are flat lifts of `F` along
`(f, f'_1)`. Their Lemma 91.6.1 difference is a class `θ` in
`Ext F (f^* 𝒥₁ ⊗ F) 1` whose connecting image in `Ext F (f^* 𝒥₃ ⊗ F) 2` is the
obstruction to lifting `F` to an `𝒪'_3`-module flat over `S'_3`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory TopologicalSpace
open CategoryTheory.Abelian (Ext)
open AlgebraicGeometry.RingedSpace
open AlgebraicGeometry.RingedSpace (Modules)
open AlgebraicGeometry.RingedSpace.Hom
open AlgebraicGeometry.RingedSpace.Modules
open AlgebraicGeometry.RingedSpace.Modules.InfinitesimalExtension
open AlgebraicGeometry.RingedSpace.Thickening.Hom.FlatLift
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.IsFirstOrderThickening
namespace SesFlatThickenings

/- Lemma 91.6.3 (1) In Situation 91.6.2, `π^* F` is an `𝒪'_1`-module flat over `S'_1`
restricting to `F` on `X`. -/

/- Lemma 91.6.3 (2) In Situation 91.6.2, `h^* F'_2` is an `𝒪'_1`-module flat over `S'_1`
restricting to `F` on `X`. -/

/- Lemma 91.6.3 (3) In Situation 91.6.2, the Lemma 91.6.1 difference of `h^* F'_2`
against `π^* F` is the class `θ` of `Ext F (f^* 𝒥₁ ⊗ F) 1`. -/

/- Lemma 91.6.3 (4) In Situation 91.6.2, the connecting map of
`0 ⟶ f^* 𝒥₃ ⊗ F ⟶ f^* 𝒥₂ ⊗ F ⟶ f^* 𝒥₁ ⊗ F ⟶ 0` sends `θ` to the Lemma 91.6.1
obstruction to lifting `F` to an `𝒪'_3`-module flat over `S'_3`. -/

end SesFlatThickenings
end AlgebraicGeometry.RingedSpace.IsFirstOrderThickening
