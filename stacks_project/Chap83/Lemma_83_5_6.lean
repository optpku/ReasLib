/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.Generated
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Limits
open _root_.Relation (EqvGen)

noncomputable section

universe u

variable {S : Scheme.{u}} {B : AlgebraicSpace S} {U : Over B}
variable (P : PreRelation U)

/- Lemma 83.5.6 (1), tag 048T: the generated pre-relation is a pre-equivalence relation. -/

/- Lemma 83.5.6 (2), tag 048T: invariance agrees for the original and generated relations. -/

/- Lemma 83.5.6 (3), tag 048T: the canonical fppf quotient-sheaf map is an isomorphism. -/

/- Lemma 83.5.6 (4), tag 048T: weak orbits agree on geometric points. -/

/- Lemma 83.5.6 (5), tag 048T: orbits agree after field extension. -/

/- Lemma 83.5.6 (6), tag 048T: both projections remain locally of finite type. -/

