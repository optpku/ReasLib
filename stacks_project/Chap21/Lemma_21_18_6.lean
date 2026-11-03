/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Complex.KFlat.Stalk
import StacksCheckRecall

@[expose] public section

/-!
# Stalkwise K-flatness

The stalk-complex functor is owned by `GrothendieckTopology.Point`; the K-flatness statements
are reusable properties of complexes of modules on a commutative ringed site.
-/

/- Lemma 21.18.6 (0DEN) (1): K-flatness passes to every module-valued stalk complex. -/

/- Lemma 21.18.6 (0DEN) (2): on a site with enough points, K-flatness is detected on all
module-valued stalk complexes. -/

#check @CategoryTheory.GrothendieckTopology.Point.moduleStalkComplex

