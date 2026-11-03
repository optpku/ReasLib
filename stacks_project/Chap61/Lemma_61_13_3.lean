/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.WContractibleCover
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry

universe u

/- Lemma 61.13.3: let Sch_proétale be a big pro-étale site as in
Definition 61.12.7. For every object T of Sch_proétale there exists a
covering {T_i ⟶ T} in Sch_proétale with each T_i affine and the spectrum
of a w-contractible ring. In particular, T_i is weakly contractible in
Sch_proétale. -/

