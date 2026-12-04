/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.AdicCompletion.RigEtale
public import ReasLib.RingTheory.AdicCompletion.RigEtale.EtaleOverComplement

/-!
# Background for rig-étale algebraization

This module re-exports adic completion and the definitions of rig-étale algebras
and continuous ring homomorphisms. A rig-étale algebra is topologically of finite
type, and some power of the base ideal annihilates the homology of its completed
naive cotangent complex in degrees zero and one. The imports also provide the
notion of étaleness over the complement of the closed set defined by the base ideal.
-/

@[expose] public section

universe u

namespace Algebra.RigEtale

end Algebra.RigEtale
