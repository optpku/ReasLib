/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Completion.IdealFiltration
import StacksCheckRecall

/-!
# Maximal-adic topology after quotient by an intersection

In the completed base category, a decreasing family of ideals containing the
maximal-adic powers induces the maximal-adic topology on the quotient by the
intersection.
-/

@[expose] public section

open IsLocalRing

universe u

/- Lemma 90.4.7: objects of the completed base category supply the commutative,
Noetherian, complete local ring hypotheses below. For `I = ⨅ i, J i`, the images
of the decreasing family `J` define the topology given by powers of the image of
`maximalIdeal R`. This image ideal is the quotient maximal ideal whenever `R ⧸ I`
is nontrivial. The mapped-ideal formulation also covers the zero quotient. -/

