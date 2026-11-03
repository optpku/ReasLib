/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Limit.AddCommGrp
import StacksCheckRecall

/-!
# Lemma 15.87.1

@stack 07KW
-/

@[expose] public section

/-
Lemma 15.87.1 (Stacks 07KW): for a sequential inverse system of abelian groups, the derived
inverse limit has cohomology only in degrees `0` and `1`; in degree zero the system is represented
by the explicit two-term Milnor complex; Mittag-Leffler systems are right acyclic; and every
complex admits a termwise right-acyclic replacement whose ordinary inverse-limit complex computes
the total right-derived functor.

The reusable owners are kept separate by mathematical role:
`DerivedLimit.RightDerived.isZero_of_one_lt`,
`DerivedLimit.Vanishes.inDegree_two`,
`DerivedLimit.Milnor.singleIso`,
`SequentialInverseSystem.IsMittagLeffler.Limit.rightAcyclic`, and
`DerivedLimit.RightAcyclic.hasMonoEmbedding`.
The termwise replacement and computation clauses are the generic
`Functor.RightAcyclic.Unbounded.Termwise` API, specialized by the degree-two vanishing bound.
-/

