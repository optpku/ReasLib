/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Cover.Fpqc.Stability
import StacksCheckRecall

open CategoryTheory
open CategoryTheory.SemiRepresentableFamily.Over
open AlgebraicGeometry

universe u v w

/- Lemma 34.9.5: if each member of a family of morphisms to `T` is flat and the family admits a
refinement by an fpqc covering of `T`, then the original family is an fpqc covering of `T`. -/

