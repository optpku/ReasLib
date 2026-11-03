/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.GroupoidScheme.StrongSplitting.EtaleLocalization

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits AlgebraicSpace

universe u

/- Lemma 79.15.5 (Existence of strong splitting)
There is an étale algebraic-space localization with a residue-field point over the
original point at which the restricted groupoid is strongly split. -/

