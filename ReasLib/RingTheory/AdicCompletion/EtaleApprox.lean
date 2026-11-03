/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import ReasLib.RingTheory.AdicCompletion.Map
public import ReasLib.RingTheory.Algebra.Quotient.BaseIdeal
public import ReasLib.RingTheory.Regular.GRing

/-!
# Étale approximation of maps of adic completions

An `A`-algebra map of `I`-adic completions of finite type algebras over a
G-ring can be approximated modulo a positive power of `I` after an étale
extension of the target that induces the canonical closed-fiber isomorphism.
-/

@[expose] public section

universe u v w x

namespace AdicCompletion.EtaleApprox

variable {A : Type u} {B : Type v} {C : Type w}
variable [CommRing A] [CommRing B] [CommRing C]
variable [Algebra A B] [Algebra A C]

end AdicCompletion.EtaleApprox
