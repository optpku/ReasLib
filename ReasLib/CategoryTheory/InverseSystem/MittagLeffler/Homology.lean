/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import ReasLib.CategoryTheory.Filtered.EssentiallyConstant.Diagram
public import ReasLib.CategoryTheory.InverseSystem.Milnor.Derived
public import ReasLib.CategoryTheory.InverseSystem.MittagLeffler.Limits

/-!
# Homology of limits of Mittag-Leffler complexes

This leaf exposes the degree-uniform comparison between homology of a sequential limit and the
limit of homology.  The comparison morphism is mathlib's canonical `limit.post` map.
@stack 0918
-/

@[expose] public section

open CategoryTheory.Limits ComplexShape

noncomputable section

universe v

namespace CategoryTheory.SequentialInverseSystem

namespace LimitHomology

end LimitHomology

end CategoryTheory.SequentialInverseSystem
