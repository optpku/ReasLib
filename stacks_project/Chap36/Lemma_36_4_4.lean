/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.GlobalSections.Filtered.Truncation
public import stacks_project.Chap36.«36_3_5_1_DerivedQCoh»

@[expose] public section

open CategoryTheory
open AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections.SpectralSequence
open CategoryTheory.FilteredComplex.Cohomology.Convergence

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

/- Lemma 36.4.4 (1): for a quasi-compact and quasi-separated scheme, the truncation
hypercohomology spectral sequence of an object of `D_QCoh(𝒪_X)` is bounded. -/

/- Lemma 36.4.4 (2): for a quasi-compact and quasi-separated scheme, the truncation
hypercohomology spectral sequence of an object of `D_QCoh(𝒪_X)` converges to its
hypercohomology. -/

end AlgebraicGeometry.Scheme.DerivedQCoh
