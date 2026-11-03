/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Spaces.FpFlatProper.OpennessOfVersality
public import ReasLib.AlgebraicGeometry.GroupoidsOver.DualObstruction.VersalAt
public import ReasLib.AlgebraicGeometry.GroupoidsOver.ObstructionTheory.OpennessOfVersality

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Spaces TopologicalSpace
open AlgebraicGeometry.GroupoidsOver

universe u

/- Remark 99.13.10 (1): Lemma 99.13.9, that `Spaces'_{fp, flat, proper}` satisfies
openness of versality over `specZ` and, after Remark 99.13.5, over any
Noetherian base `S`, can also be shown by the two Artin routes below. In both
cases one uses the deformation and obstruction theory of Cotangent Section
92.23 to translate the needed properties into Ext-groups to which Lemma
75.23.3 applies. The obstruction-theory route, using the full cotangent
complex, is the standard method. -/

/- Remark 99.13.10 (2): the first alternative is Artin's Axioms Lemma 98.24.4
(dual obstruction), as in the first proof of Lemma 99.5.11. -/

/- Remark 99.13.10 (3): the second, standard alternative is an obstruction
theory as in Artin's Axioms Lemma 98.22.2, as in the second proof of Lemma
99.5.11. -/

