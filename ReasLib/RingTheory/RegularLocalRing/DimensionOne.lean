/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Cotangent dimension of a regular local ring

This leaf exposes the finite-dimensional specialization of Mathlib's regular-local
cotangent-space identity.  The generic `d`-version is the reusable owner; the one-dimensional
name is retained as a source-facing bridge for the chapter.
-/

@[expose] public section

universe u

open IsLocalRing

namespace IsRegularLocalRing

variable {R : Type u} [CommRing R] [IsRegularLocalRing R]

end IsRegularLocalRing

variable {R : Type u} [CommRing R] [IsRegularLocalRing R]

