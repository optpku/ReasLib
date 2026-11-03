/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Limit.FinitePresentation
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry

universe u

/- Lemma 32.10.1 (1): every scheme of finite presentation over the limit descends to a
scheme of finite presentation over some stage, up to isomorphism over the limit. -/

/- Lemma 32.10.1 (2): a morphism between the limit pullbacks of two schemes of finite
presentation over one stage descends to a morphism over some later stage. -/

/- Lemma 32.10.1 (3): two morphisms between schemes of finite presentation over one stage
that agree after pullback to the limit agree after pullback to some later stage. -/

