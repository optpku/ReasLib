/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.LinearAlgebra.TensorPower.Insertion
import StacksCheckRecall

/-!
# Generator presentations of symmetric and exterior powers

The slot operations, relation maps, and their fine-grained kernel, exactness,
and surjectivity API are owned by `TensorPower.Insertion`.

@stack 00DP
-/

@[expose] public section

#check @TensorPower.Insertion.SlotPair
#check @TensorPower.Insertion.insert
#check @TensorPower.Insertion.Exterior.relationMap
#check @TensorPower.Insertion.Symmetric.relationMap

