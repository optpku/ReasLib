/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Cover.H
public import ReasLib.AlgebraicGeometry.Scheme.BaseChange.Basic
public import ReasLib.CategoryTheory.Sites.Family.Covering
public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Singleton.Over
public import ReasLib.AlgebraicGeometry.Scheme.Sites.ChosenPresentation
public import ReasLib.CategoryTheory.Sites.PrecoverageStability

/-!
# Chosen presentations of big h sites

The h precoverage consists of presieves represented by h covering families.
A chosen big h site is an explicit small presentation of this precoverage.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace AlgebraicGeometry

namespace Scheme

/-- The precoverage on schemes whose covering presieves are represented by
indexed h covering families. -/
def hPrecoverage : Precoverage Scheme.{u} where
  coverings := fun T ↦ {R | ∃ (ι : Type u) (X : ι → Over T),
    R = Presieve.ofArrows (fun i ↦ (X i).left) (fun i ↦ (X i).hom) ∧ HCovering X}

end Scheme

end AlgebraicGeometry
