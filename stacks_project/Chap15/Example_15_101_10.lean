/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.Nodal

@[expose] public section

open CategoryTheory
open CategoryTheory.Abelian
open CategoryTheory.Limits
open IadicFiniteModuleSystem.Ext

noncomputable section

universe u

/-!
Example 15.101.10: for `A = k[[x, y]] / (x * y)`, `I = (x)`, and
`M = N = A / (y)`, the ambient group `Ext²_A(M, N)` is linearly equivalent to `k`, while every
positive reduced group `Ext²_{A / I ^ n}(M / I ^ n M, N / I ^ n N)` vanishes.

The reusable objects, explicit resolution windows, and computation theorem are owned by
`IadicFiniteModuleSystem.Ext.Nodal`.

@stack 0EH2
-/

#check @Nodal.Ring
#check @Nodal.idealX
#check @Nodal.quotientModule
#check @Nodal.ambientProjectiveResolution

