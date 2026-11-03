/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Algebra.TensorProduct.Admissibility
import StacksCheckRecall

@[expose] public section

open Algebra.TensorProduct
open scoped Topology

universe u

/- Lemma 87.4.12 (1): If B → A and B → C are continuous homomorphisms of
linearly topologized rings and A and C are weakly pre-admissible, then
A ⊗̂_B C is weakly admissible. -/

/- Lemma 87.4.12 (2): If B → A and B → C are continuous homomorphisms of
linearly topologized rings and A and C are pre-admissible, then
A ⊗̂_B C is admissible. -/

/- Lemma 87.4.12 (3): If B → A and B → C are continuous homomorphisms of
linearly topologized rings and A and C have a countable fundamental system
of open ideals, then A ⊗̂_B C has a countable fundamental system of open
ideals. -/
@[stacks 0GB4] #check (Algebra.TensorProduct.Completed.isCountablyGenerated_nhds :
  ∀ {B A C : Type u} [CommRing B] [CommRing A] [CommRing C]
    [Algebra B A] [Algebra B C]
    [TopologicalSpace B] [TopologicalSpace A] [TopologicalSpace C]
    [IsTopologicalRing B] [IsLinearTopology B B]
    [IsTopologicalRing A] [IsLinearTopology A A]
    [IsTopologicalRing C] [IsLinearTopology C C]
    [(nhds (0 : A)).IsCountablyGenerated] [(nhds (0 : C)).IsCountablyGenerated]
    (hA : Continuous (algebraMap B A)) (hC : Continuous (algebraMap B C)),
    (nhds (0 : Completed B A C)).IsCountablyGenerated)

/- Lemma 87.4.12 (4): If B → A and B → C are continuous homomorphisms of
linearly topologized rings and A and C are pre-adic with finitely generated
ideals of definition, then A ⊗̂_B C is adic and has a finitely generated
ideal of definition. -/

/- Lemma 87.4.12 (5): If B → A and B → C are continuous homomorphisms of
linearly topologized rings, A and C are pre-adic Noetherian rings, and
B ⧸ topologicalNilradical B →+* A ⧸ topologicalNilradical A is of finite
type, then A ⊗̂_B C is adic Noetherian. -/

