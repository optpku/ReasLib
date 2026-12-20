/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.FirstOrderThickening.Solution
public import ReasLib.AlgebraicGeometry.RingedSpace.FirstOrderThickening.Trivialization

/-!
# Split square-zero solution of the identity ringed-space diagram

The identity diagram 0 ⟶ 0 ⟶ 𝒪_S ⟶ 𝒪_S ⟶ 0 with zero kernel map 0 ⟶ 𝒢 admits
the split solution whose middle ringed space is `ofModuleSpace G`, with
structure sheaf 𝒢 ⊕ 𝒪_X.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry.RingedSpace
open AlgebraicGeometry.RingedSpace.Hom
open AlgebraicGeometry.RingedSpace.IsFirstOrderThickening hiding Hom
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Thickening
namespace Solution

/-- The unique map `Ker(id : S ⟶ S) ⟶ f_* 𝒢` in the identity diagram. -/
def zeroKernelMap {S X : RingedSpace.{u}} (f : X ⟶ S) (G : X.Modules) :
    Hom.idealModule (𝟙 S) ⟶ (f _*).obj G :=
  0

end Solution
end AlgebraicGeometry.RingedSpace.Thickening
