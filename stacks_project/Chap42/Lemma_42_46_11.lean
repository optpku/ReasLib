/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Derived.Tensor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Tensor
public import stacks_project.Chap42.Lemma_42_43_4
public import stacks_project.Chap42.Lemma_42_45_3
public import stacks_project.Chap42.Lemma_42_46_11_VirtualRank
public import stacks_project.Chap42.Remark_42_46_8

@[expose] public section

open CategoryTheory
open scoped BigOperators DirectSum CategoryTheory.DerivedCategory.DerivedTensor

noncomputable section

universe u

namespace AlgebraicGeometry.ChernClass.Derived

open RingedSpace.ModuleDerived

/- Lemma 42.46.11 (1): The first Chern class of a derived tensor product is the virtual-rank-weighted sum
of the first Chern classes of its factors. -/

/- Lemma 42.46.11 (2): The second Chern class of a derived tensor product has the five-term integral
expansion in the Chern classes and generalized binomial virtual-rank classes of its factors. -/

/- Lemma 42.46.11 (3): The degree components of the Chern character of a derived tensor product are
the convolution of the components of the Chern characters of its factors. -/

/- Lemma 42.46.11 (4): The Newton classes of a derived tensor product are the binomial convolution
of the Newton classes of its factors. -/

end AlgebraicGeometry.ChernClass.Derived
