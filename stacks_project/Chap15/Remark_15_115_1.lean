/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DiscreteValuationRing.Extension.BaseChange.Normalization
public import ReasLib.RingTheory.DiscreteValuationRing.Extension.WeakSolution
import StacksCheckRecall

@[expose] public section

/-!
# Remark 15.115.1

The reusable owners for the reduced tensor-product normalization, its finite product factors, and
the DVR/Henselian consequences live in ReasLib.  This source-facing file is a tagged recall block;
it deliberately introduces no second chapter owner.

@stack 09EM
-/

open integralClosure.BaseChange DVR.BaseChange FieldExtension.TensorProduct

/- Remark 15.115.1: the comparison map and its pure-tensor formula. -/

/- Remark 15.115.1: a finite reduced generic fiber is a nonempty finite product of finite field
extensions of `L`; the `AlgProduct` owner records the `L`-algebra structures explicitly. -/
@[stacks 09EM "Remark 15.115.1: finite algebra product decomposition"]
#check @AlgProduct.Decomposition.Finite
@[stacks 09EM "Remark 15.115.1: finite product of generic-fiber fields"]
#check @reduced_finiteProductOfFields
@[stacks 09EM "Remark 15.115.1: generic-fiber branch fields"]
#check @reduced_localization_isField
@[stacks 09EM "Remark 15.115.1: reduced generic fiber"]
#check @reduced_isReduced
@[stacks 09EM "Remark 15.115.1: finite-dimensional generic fiber"]
#check @reduced_finiteDimensional
@[stacks 09EM "Remark 15.115.1 (7), separable tensor product reduction equivalence"]
#check @tensorEquivReduced
@[stacks 09EM "Remark 15.115.1 (7), finite product of finite separable fields"]
#check @reduced_finiteProductOfSeparableFields

/- Remark 15.115.1 (1): the source normalization is Dedekind and the target normalization is a
finite product of Dedekind domains. -/

/- Remark 15.115.1 (3): maximal branches give extensions of discrete valuation rings. -/

/- Remark 15.115.1 (4): a Henselian source has a single DVR normalization branch. -/

/- Remark 15.115.1 (5): a Henselian target has a unique branch over each source branch. -/

/- Remark 15.115.1 (6): purely inseparable base change preserves both DVR normalizations. -/

/- Remark 15.115.1 (7): finite separable base change is unreduced-free and gives finite
normalizations. -/

/- Remark 15.115.1 (8): a Nagata source has finite normalization. -/

/- Remark 15.115.1 (9): a Nagata target has finite normalization. -/

