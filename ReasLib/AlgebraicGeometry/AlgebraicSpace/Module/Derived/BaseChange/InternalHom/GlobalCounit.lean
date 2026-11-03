/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.GlobalSections.AffineBaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Pullback.InternalHom.Canonical

/-! # Scalar-valued derived Hom and counits under affine base change -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom.DerivedBaseChange.GlobalHom

variable {A B : CommRingCat.{u}} {φ : A ⟶ B}
variable {X X' : AlgebraicSpace (Spec A)} {g' : X' ⟶ X}
variable {f' : X' ⟶ ofOver (Over.mk (Spec.map φ))}
variable {f : X ⟶ ofOver (Over.mk (𝟙 (Spec A)))}

end AlgebraicGeometry.AlgebraicSpace.Hom.DerivedBaseChange.GlobalHom

namespace AlgebraicGeometry.AlgebraicSpace.TorIndependentBaseChange.GlobalHom

end AlgebraicGeometry.AlgebraicSpace.TorIndependentBaseChange.GlobalHom
