/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.Refinement
import StacksCheckRecall

universe u w

open CategoryTheory

/- Lemma 61.31.1: for a big pro-étale site Sch_proétale as in
Definition 61.12.7 and T in that site, every ambient pro-étale covering
{T_i ⟶ T} is refined by some covering {U_j ⟶ T} that lies in the site. -/

