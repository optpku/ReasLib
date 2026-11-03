/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Curve.Prestable.Genus
import StacksCheckRecall

/-!
# Prestable curves of a given genus

The prestable locus decomposes into open-and-closed genus strata. Membership
is characterized by the rank of the first structure-sheaf higher direct image,
and over a field by nodality, dimension, canonical global functions, and genus.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Spaces.Curves

/- Lemma 109.20.3 (1): every prestable family has a pairwise disjoint clopen
cover of its base representing the fixed-genus strata under cartesian base change. -/

/- Lemma 109.20.3 (2): a family belongs to the genus-g prestable stratum
precisely when it is prestable and its first higher direct image has rank g. -/

/- Lemma 109.20.3 (3): a proper scheme of dimension at most one over a field
belongs to the genus-g prestable stratum precisely when it is at-worst-nodal,
has dimension one, has canonical global functions equal to the field, and has genus g. -/

end AlgebraicGeometry.AlgebraicSpace.Spaces.Curves
