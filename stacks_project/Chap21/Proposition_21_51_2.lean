/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Limit.WeaklyContractible
public import ReasLib.CategoryTheory.DerivedCategory.HomotopyLimit.Single
import StacksCheckRecall

@[expose] public section

/-!
# Proposition 21.51.2

The ordinary, derived-product, and Milnor consequences of having enough weakly contractible
objects are maintained by their reusable `ReasLib` owners.
-/

/- Proposition 21.51.2 (0947) (1): exactness of module sheaves is detected by sections on a
covering basis of weakly contractible objects. -/

/- Proposition 21.51.2 (0947) (2): every compatible comparison with the lower-truncation
homotopy limit is an isomorphism. -/

/- Proposition 21.51.2 (0947) (3): an inverse system with epimorphic transitions has an
epimorphic projection from its limit to the zeroth stage. -/

/- Proposition 21.51.2 (0947) (4): products of module sheaves are exact. -/

/- Proposition 21.51.2 (0947) (5): localization to the derived category preserves products of
representative complexes. -/

/- Proposition 21.51.2 (0947) (6): a homotopy limit of degree-zero objects has no cohomology in
degrees strictly greater than one. -/

/- The degree-one term in (6) is the canonical Milnor cokernel. -/

/- The canonical first derived limit is the cokernel of the Milnor difference map. -/

/- Proposition 21.51.2 (0947) (7): cohomology of a sequential homotopy limit lies in the
canonical Milnor short exact sequence. -/

