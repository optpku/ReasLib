/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Module.MeromorphicSection.Reduced
import StacksCheckRecall

open CategoryTheory Opposite TopologicalSpace
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry nonZeroDivisors

noncomputable section

universe u

/- Lemma 31.25.1 (1): the meromorphic-function sheaf is the product of the direct images of the
residue fields at the generic points of the irreducible components. -/

/- Lemma 31.25.1 (2): the meromorphic-function sheaf is bundled as a quasicoherent algebra over
the structure sheaf. -/

/- Lemma 31.25.1 (3): the meromorphic-function algebra is quasicoherent as a module over the
structure sheaf. -/

/- Lemma 31.25.1 (4): meromorphic sections of a quasicoherent module are the coproduct of the
direct images of the module stalks at the generic points. -/

/- Lemma 31.25.1 (5): meromorphic sections of a quasicoherent module are the product of the
direct images of the module stalks at the generic points. -/

/- Lemma 31.25.1 (6): meromorphic sections of a quasicoherent module are quasicoherent over the
structure sheaf. -/

/- Lemma 31.25.1 (7): the local meromorphic denominators are exactly the non-zero-divisors in
the local ring. -/

/- Lemma 31.25.1 (8): every meromorphic-function stalk is the total quotient ring of the local
ring. -/

/- Lemma 31.25.1 (9): meromorphic functions on an affine open form the total quotient ring of
its regular functions. -/

/- Lemma 31.25.1 (10): the rational-function ring is the ring of global meromorphic
functions. -/

