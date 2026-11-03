/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Module.MeromorphicSection.FiniteComponents
import StacksCheckRecall

open CategoryTheory Opposite TopologicalSpace
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry nonZeroDivisors

noncomputable section

universe u

/- Lemma 31.23.6 (1): the meromorphic-function sheaf is the product of the direct images of the
local rings at the generic points of the irreducible components. -/

/- Lemma 31.23.6 (2): the coproduct and product of the pushed-forward generic-point stalk
modules agree. -/

/- Lemma 31.23.6 (3): the meromorphic-function algebra is quasi-coherent as a module over the
structure sheaf. -/

/- Lemma 31.23.6 (4): the meromorphic-function sheaf is bundled as a quasi-coherent algebra over
the structure sheaf. -/

/- Lemma 31.23.6 (5): the meromorphic-section module is the product of the direct images of its
generic-point stalks. -/

/- Lemma 31.23.6 (6): the meromorphic-section module of a quasi-coherent module is
quasi-coherent. -/

/- Lemma 31.23.6 (7): the stalk of canonical meromorphic denominators is the submonoid of
non-zero-divisors in the local ring. -/

/- Lemma 31.23.6 (8): every meromorphic-function stalk is the total quotient ring of the local
ring. -/

/- Lemma 31.23.6 (9): meromorphic functions on an affine open form the total quotient ring of
its regular functions. -/

/- Lemma 31.23.6 (10): the rational-function ring is the ring of global meromorphic
functions. -/

