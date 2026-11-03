/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Normalization.Curve.LocallyNoetherian

@[expose] public section

/-!
# Lemma 33.41.1 Canonical Recall

The shared curve-normalization API owns these statements.  This chapter file
keeps the source order and label without maintaining source-specific aliases.
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Normalization.Curve

/- Lemma 33.41.1 (1): the normalization morphism of a one-dimensional locally Noetherian
scheme is integral. -/

/- Lemma 33.41.1 (2): the normalization morphism of a one-dimensional locally Noetherian
scheme is surjective. -/

/- Lemma 33.41.1 (3): normalization induces a bijection on irreducible components. -/

/- Lemma 33.41.1 (4): normalization factors through reduction. -/

/- Lemma 33.41.1 (5): the factor through reduction is the normalization of the reduction. -/

/- Lemma 33.41.1 (6): the factor through reduction is birational. -/

/- Lemma 33.41.1 (7): the normalization pushforward stalk at a closed point identifies with the
integral closure in the reduced total quotient ring. -/

/- Lemma 33.41.1 (8): normalization fibers are finite. -/

/- Lemma 33.41.1 (9): normalization has finite residue-field extensions. -/

/- Lemma 33.41.1 (10): normalization has a disjoint cover by integral normal locally
Noetherian opens. -/

/- Lemma 33.41.1 (11): affine opens of normalization are spectra of finite products of Dedekind
domains. -/

end AlgebraicGeometry.Scheme.Normalization.Curve
