/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Localization.Away.Basic
public import ReasLib.RingTheory.AdicCompletion.NaiveCotangent.CompletionPresentation
public import ReasLib.RingTheory.AdicCompletion.RigEtale
public import ReasLib.RingTheory.Algebra.Quotient.BaseIdeal
public import ReasLib.RingTheory.Henselian.Pair.BaseChange
public import ReasLib.RingTheory.Henselian.Pair.Completion
public import ReasLib.RingTheory.Etale.Complement
public import ReasLib.RingTheory.Ideal.OneAdd

/-!
# Rig-étale completions and étaleness away from a closed set
-/

@[expose] public section

universe u

open Algebra Algebra.NaiveCotangent.Adic

namespace Algebra.RigEtale

end Algebra.RigEtale

open RingPairCat

namespace Algebra.IsEtaleOverComplement

end Algebra.IsEtaleOverComplement
