/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Extension.Compatible
import StacksCheckRecall

/-!
# Compatible maps of mixed-scalar extensions along a first-order thickening

Along a first-order thickening, a compatible `𝒪_{X'}`-linear map of 08L4 extensions makes the
restricted infinitesimal-map square commute, and the fiber of such maps is a principal
homogeneous space under `Hom_{𝒪_X}(ℱ, ℒ)`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open AlgebraicGeometry.RingedSpace
open AlgebraicGeometry.RingedSpace.Hom
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Hom
namespace ModuleExtension

open CompatibleMap

/-
Lemma 91.4.1 (1) Let `i : (X, 𝒪_X) ⟶ (X', 𝒪_{X'})` be a first-order thickening of ringed
spaces. Given mixed-scalar extensions `0 ⟶ 𝒦 ⟶ ℱ' ⟶ ℱ ⟶ 0` and `0 ⟶ ℒ ⟶ 𝒢' ⟶ 𝒢 ⟶ 0` as in
91.4.0.1 and maps `φ : ℱ ⟶ 𝒢` and `ψ : 𝒦 ⟶ ℒ`, any compatible `φ' : ℱ' ⟶ 𝒢'` makes the
infinitesimal comparison square commute.
-/

/-
Lemma 91.4.1 (2) Let `i : (X, 𝒪_X) ⟶ (X', 𝒪_{X'})` be a first-order thickening of ringed
spaces. Given mixed-scalar extensions as in 91.4.0.1 and maps `φ : ℱ ⟶ 𝒢` and `ψ : 𝒦 ⟶ ℒ`,
the compatible middle maps form, when nonempty, a principal homogeneous space under
`Hom_{𝒪_X}(ℱ, ℒ)`.
-/

end ModuleExtension
end AlgebraicGeometry.RingedSpace.Hom
