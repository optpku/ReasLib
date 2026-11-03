/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Algebra.TensorProduct.RightAlgebra
public import stacks_project.Chap10.Lemma_10_127_13.TailApproximation
public import stacks_project.Chap10.Lemma_10_127_9.ApproximationBridge
public import ReasLib.RingTheory.DirectLimit.Algebra.Approximation.Essential.Finiteness
public import ReasLib.RingTheory.DirectLimit.Algebra.Approximation.Limit
public import ReasLib.RingTheory.DirectLimit.Algebra.Tensor
public import ReasLib.Algebra.Category.ModuleCat.Tor.Ideal
public import stacks_project.Chap10.Lemma_10_99_14
public import stacks_project.Chap10.Lemma_10_100_2
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

universe uR uS uM

open scoped TensorProduct Algebra.TensorProduct.Right
open Ring.DirectLimit.Algebra.Approximation.Hom

section

variable {R : Type uR} {S : Type uS} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
variable {f : R →+* S} [IsLocalHom f]
variable {M : Type uM} [AddCommGroup M] [_root_.Module S M]

namespace DirectedLocalHomApproximation.Module

end DirectedLocalHomApproximation.Module

end
