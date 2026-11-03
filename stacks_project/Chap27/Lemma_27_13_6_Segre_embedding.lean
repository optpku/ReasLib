/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.ProjectiveSpace.Segre

open CategoryTheory
open CategoryTheory.Limits

universe u

/- Lemma 27.13.6 (Segre embedding): for every scheme `S` and chosen relative projective spaces
of dimensions `n` and `m`, their fibre product over `S` admits a closed immersion over `S` into
a relative projective space of dimension `n * m + n + m`. -/

