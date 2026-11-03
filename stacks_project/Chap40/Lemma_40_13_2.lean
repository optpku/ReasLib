/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.Restriction.EtaleNeighborhood
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Hom.FiniteType

universe u

/- Lemma 40.13.2: under the hypotheses of Lemma 40.13.1 and universal closedness
of the arrow map, an elementary étale neighborhood admits a finite clopen canonical
restriction with the prescribed distinguished point and object and arrow fibres. -/

