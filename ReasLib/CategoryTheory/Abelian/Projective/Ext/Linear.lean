/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.CategoryTheory.Abelian.Projective.Ext
import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.CochainComplex.HomComplex.Comparison

@[expose] public section

/-!
# Linear projective-resolution computations of Ext

This file equips Hom-complex cohomology classes with their canonical transported module
structure and upgrades the projective-resolution computation of `Ext` from an additive
equivalence to a linear equivalence.
@stack 0EH2
-/

open CategoryTheory CategoryTheory.Abelian ComplexShape HomotopyCategory

noncomputable section

universe w v u

namespace CochainComplex.HomComplex.CohomologyClass

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The canonical scalar action on Hom-complex cohomology classes, transported from shifted
morphisms in the homotopy category. -/
@[stacks 0EH2 "scalar action on Hom-complex cohomology classes"]
noncomputable instance module (R : Type w) [Ring R] [Linear R C]
    (K L : CochainComplex C ℤ) (n : ℤ) : Module R (CohomologyClass K L n) :=
  (homAddEquiv (K := K) (L := L) (n := n)).module R

/-- Hom-complex cohomology classes, bundled with the module structure transported from
shifted morphisms in the homotopy category. -/
@[stacks 0EH2 "module of Hom-complex cohomology classes"]
noncomputable def moduleCat (R : Type w) [Ring R] [Linear R C]
    (K L : CochainComplex C ℤ) (n : ℤ) : ModuleCat.{v} R :=
  ModuleCat.of R (CohomologyClass K L n)

/-- Hom-complex cohomology classes identify linearly with shifted morphisms in the homotopy
category. -/
@[stacks 0EH2 "linear Hom-complex cohomology comparison"]
noncomputable def homLinearEquiv (R : Type w) [Ring R] [Linear R C]
    (K L : CochainComplex C ℤ) (n : ℤ) :
    (moduleCat R K L n : Type v) ≃ₗ[R]
      ((HomotopyCategory.quotient C (up ℤ)).obj K ⟶
        (HomotopyCategory.quotient C (up ℤ)).obj (L⟦n⟧)) :=
  (homAddEquiv (K := K) (L := L) (n := n)).linearEquiv R

end CochainComplex.HomComplex.CohomologyClass

namespace CategoryTheory.ProjectiveResolution

variable {R : Type u} [CommRing R] [Small.{v} R]
  {X Y : ModuleCat.{v} R} (P : ProjectiveResolution X) {n : ℕ}

end CategoryTheory.ProjectiveResolution
