/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.Algebra.Algebra.ZMod
public import ReasLib.FieldTheory.GeometricRegularity
public import ReasLib.FieldTheory.PurelyInseparable.OnePthRoot
public import ReasLib.RingTheory.LocalRing.ResidueField.Cotangent.BaseChange
public import ReasLib.RingTheory.LocalRing.ResidueField.Cotangent.JacobiZariski
public import ReasLib.RingTheory.RegularLocalRing.SerreCondition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Geometric regularity criteria for local algebras

This leaf owns the positive-characteristic local criterion relating geometric
regularity, finite purely inseparable tests, first cotangent homology, and
Kaehler differentials over the prime field.

@stack 07E5
-/

@[expose] public section

open IsLocalRing IntermediateField
open scoped TensorProduct

noncomputable section

universe u v

namespace Algebra

end Algebra
