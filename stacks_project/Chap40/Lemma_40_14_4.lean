/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.GroupoidScheme.AffineOpen.Thickening
public import stacks_project.Chap39.Lemma_39_13_4_Groupoid

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

/- Lemma 40.14.4: A finite, finitely presented groupoid over a quasi-separated object
scheme admits an invariant affine open and an invariant affine thickening of finite
presentation inside it containing any prescribed finite family of points whose orbits
consist of generic points. The thickened subscheme is affine, and both endpoint maps of
the restricted groupoid are finite locally free. -/

