/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap52.Lemma_52_7_1
public import stacks_project.Chap52.Remark_52_6_13_Comparison_with_completion
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.RingedSpace
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Completion.Quotients
import StacksCheckRecall
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

open CategoryTheory CategoryTheory.Limits RingedSite.Hom.ModuleDerived
open SheafOfModules.RingedSite.IdealSheaf
open AlgebraicGeometry

universe u

/- Lemma 52.7.2 (1): a derived completion is a homotopy limit of the positive
tower of derived ideal-power quotients. -/

/- Lemma 52.7.2 (2): the cohomology sheaf of the derived completion of a
pseudo-coherent derived module is the inverse limit of its positive ideal-power
quotient tower. -/

/- Lemma 52.7.2 (3): the derived completion of a coherent module is the
degree-zero object on the inverse limit of its positive ideal-power quotients. -/

/- Lemma 52.7.2 (4): the ordinary inverse limit of the positive ideal-power
quotient tower of a coherent module computes its homotopy limit. -/

/- Lemma 52.7.2 (5): a derived completion of a coherent module has zero
hypercohomology in every nonzero integer degree on every affine open. -/

