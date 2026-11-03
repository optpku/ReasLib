/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.TorDimension.FlatRepresentative.Pullback
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 21.46.4

The canonical lower-bounded flat-representative predicate records the support, K-flatness, and
termwise flatness needed both to characterize lower Tor-amplitude and to apply pullback-stability
results without choosing a second representative.
-/

/- Lemma 21.46.4 (0F1M): a derived module sheaf has lower Tor-amplitude at least `a` exactly when
it admits a K-flat, termwise-flat cochain representative supported in degrees `≥ a`. -/

#check @CategoryTheory.DerivedCategory.flatRepresentativeGE

end
