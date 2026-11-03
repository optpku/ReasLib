/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Normalization.Compactification

@[expose] public section

open AlgebraicGeometry
open CategoryTheory Limits
open scoped AlgebraicGeometry

universe u

/-
Lemma 33.43.7: a separated finite-type scheme of dimension at most one over a field has, after a
finite purely inseparable extension, a normalized base change whose finitely many irreducible
components admit compatible dense smooth projective geometrically irreducible compactifications
over finite separable extensions.
-/

