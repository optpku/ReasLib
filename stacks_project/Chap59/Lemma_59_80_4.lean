/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.Normal
public import ReasLib.AlgebraicGeometry.Scheme.Normal.StrictHenselian
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

/- Lemma 59.80.4 (1): A separated étale morphism over an integral normal scheme with
separably closed function field is an indexed coproduct of open immersions. -/

/- Lemma 59.80.4 (2): Every stalk ring of an integral normal scheme with separably closed
function field is strictly henselian. -/

