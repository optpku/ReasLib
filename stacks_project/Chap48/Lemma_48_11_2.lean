/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap48.Lemma_48_11_1
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Coextension
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

open AlgebraicGeometry

namespace AlgebraicGeometry
namespace Scheme

variable {X Y : Scheme.{u}} (f : Y ⟶ X) [IsAffineHom f]

/- Lemma 48.11.2: for an affine morphism `f : Y ⟶ X`, total right-derived
coextension along `𝒪_X ⟶ f_*𝒪_Y` is right adjoint to derived restriction of scalars. -/

end Scheme
end AlgebraicGeometry
