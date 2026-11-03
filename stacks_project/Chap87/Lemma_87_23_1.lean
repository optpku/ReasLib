/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Topology.Adic.Hom.Taut
public import ReasLib.RingTheory.Topology.Adic.Taut
import StacksCheckRecall

/-!
# Lemma 87.23.1

Adic and taut continuous homomorphisms of pre-adic rings, and their
equivalence on `WAdm^{adic*}`.
-/

@[expose] public section

universe u v

/- Lemma 87.23.1 (1): Let `A` and `B` be pre-adic topological rings and let
`φ : A →+* B` be a continuous ring homomorphism. If `φ` is adic, then `φ` is taut. -/

/- Lemma 87.23.1 (2): Let `A` and `B` be pre-adic topological rings and let
`φ : A →+* B` be a continuous ring homomorphism. If `B` is complete, `A` has a
finitely generated ideal of definition, and `φ` is taut, then `φ` is adic. -/

/- Lemma 87.23.1 (3): on the category `WAdm^{adic*}` of adic rings with a
finitely generated ideal of definition, a continuous homomorphism `φ : A →+* B`
is adic if and only if it is taut. -/

