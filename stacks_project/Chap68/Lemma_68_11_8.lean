/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Etale.Neighborhood.Henselization
public import ReasLib.RingTheory.Henselian.Henselization
public import stacks_project.Chap68.Definition_68_11_7_HenselianLocalRing
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.HenselianLocalRing.Henselization
import StacksCheckRecall

/-!
# Henselian local rings of decent algebraic spaces along elementary neighbourhoods

The henselian local ring of a decent algebraic space at a point identifies with the
henselization of the Zariski local ring of any elementary étale neighbourhood.
-/

@[expose] public section

universe u

open AlgebraicGeometry AlgebraicSpace EtaleNeighborhood
open CategoryTheory CategoryTheory.Limits

/- Lemma 68.11.8: The henselian local ring of a decent algebraic space at a point
is the henselization of the local ring of any elementary étale neighbourhood. -/

