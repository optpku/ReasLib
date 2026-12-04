/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
public import ReasLib.AlgebraicGeometry.RingedSpace.IdealSubobject.Kernel
public import ReasLib.AlgebraicGeometry.Crystalline.Site
public import ReasLib.RingTheory.DividedPowers.SecondOrder
public import Mathlib.RingTheory.DividedPowers.SubDPIdeal

/-!
# Relative setting for the crystalline diagonal

This module fixes a scheme over the closed subscheme defined by a
divided-power ideal sheaf. Compatibility of the divided powers with restriction
to basic affine opens supplies the base data for studying the diagonal of
crystalline thickenings and its second-order divided-power ideal.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Crystalline
open DividedPowers

@[expose] public section

universe u

namespace AlgebraicGeometry.Scheme.Crystalline.Diagonal

variable {S : Scheme.{u}} {I : S.IdealSheafData}
variable {γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V)}
variable {h_compatible :
    ∀ (V : S.affineOpens) (f : Γ(S, V)),
      (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
        (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom}
variable {X : Scheme.{u}} {x₀ : X ⟶ I.subscheme}

end AlgebraicGeometry.Scheme.Crystalline.Diagonal
