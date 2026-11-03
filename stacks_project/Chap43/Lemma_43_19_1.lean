/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Analysis.Complex.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Diagonal
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry

universe u

/- Lemma 43.19.1 (1): for coherent modules on a nonsingular variety, Tor against the
structure sheaf of the diagonal identifies with the diagonal pushforward of Tor. -/

/- Lemma 43.19.1 (2): derived pullback along the diagonal identifies the exterior derived
tensor product of two quasicoherent complexes with their derived tensor product. -/

/- Lemma 43.19.1 (3): tensoring the structure sheaf of the diagonal with an exterior derived
tensor product identifies with the diagonal pushforward of the derived tensor
product. -/

