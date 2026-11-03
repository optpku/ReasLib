/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.AdicCompletion.RigSmooth.Algebraization
import StacksCheckRecall

/-!
# Algebraization of rig-smooth algebras over G-rings

A rig-smooth algebra over a Noetherian G-ring is isomorphic to the `I`-adic
completion of a finite type algebra.
-/

@[expose] public section

universe u

/- Proposition 88.6.3: Let `I` be an ideal of a Noetherian G-ring `A`. Let
`B` be an object of (88.2.0.2), i.e. an `A`-algebra which is
`Algebra.TopologicallyFiniteType I B`. If `B` is rig-smooth over `(A, I)`,
then there exists a finite type `A`-algebra `C` and an `A`-algebra
isomorphism `B ≃ₐ[A] C^∧`, where `C^∧` is
`AdicCompletion (I.map (algebraMap A C)) C`. -/

