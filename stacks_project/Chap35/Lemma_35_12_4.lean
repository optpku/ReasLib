/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.FppfRestriction.Cohomology
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Module.Quasicoherent.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Module.Quasicoherent.Pushforward
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

/- Lemma 35.12.4: for a big-fppf module sheaf whose selected small-site
restriction is quasi-coherent and whose canonical flat locally finitely
presented base-change maps are isomorphisms, objectwise fppf cohomology agrees
with cohomology on the selected small Zariski or small étale site. -/

