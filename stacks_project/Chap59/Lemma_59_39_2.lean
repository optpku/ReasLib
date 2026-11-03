/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Zariski.SmallToBig.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SmallToBig.Sections
public import stacks_project.Chap59.Lemma_59_39_1
import StacksCheckRecall

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped MorphismOfTopoiIn

universe u

namespace AlgebraicGeometry.Scheme

/- Lemma 59.39.2 (1): Zariski inverse-image sections are canonically identified
with global sections of small-site pullback. -/

/- Lemma 59.39.2 (2): Étale inverse-image sections are canonically identified
with global sections of small-site pullback. -/

/- Lemma 59.39.2 (3): Small-to-big Zariski inverse image satisfies fpqc descent. -/

/- Lemma 59.39.2 (4): Small-to-big étale inverse image satisfies fpqc descent. -/

end AlgebraicGeometry.Scheme
