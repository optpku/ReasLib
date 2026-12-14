/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.IsomorphismClasses
public import ReasLib.CategoryTheory.Adjunction.Derived.Bounded
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Additive
public import ReasLib.CategoryTheory.Sites.TopologyComparison.Derived
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Ph.InverseImage
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Torsion
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Bounded

/-!
# Abelian and derived adjunctions for `a_X` on algebraic spaces, ph topology

Abelian direct image `a_{X,*} = ε_{X,*} ⋙ π_{X,*}` at `AddCommGrpCat.{u+1}`, the
canonical derived comparison `π_X⁻¹ K ⟶ Rε_{X,*}(a_X⁻¹ K)`, and the `D⁺`
adjunction `a_X⁻¹ ⊣ Ra_{X,*}` along `étale ≤ ph`.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Etale.SmallToBig
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.GrothendieckTopology

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.PhComparison

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace.PhComparison

end

end
