/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.GScheme.Locality

/-!
# Local criteria for G-schemes

A scheme is a G-scheme if and only if every affine-open section ring is a
G-ring, equivalently if some affine open cover has G-ring section rings, and
equivalently if some open cover consists of G-scheme open subschemes. Every
open subscheme of a G-scheme is a G-scheme.

This terminology is nonstandard: a G-scheme here is not a scheme equipped
with an action of a finite group or group scheme.
-/

@[expose] public section

open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

/- Lemma [Stacks 0HA5] (1): a scheme is a G-scheme if and only if the section
ring of every affine open is a G-ring. -/

/- Lemma [Stacks 0HA5] (2): a scheme is a G-scheme if and only if some affine
open cover has G-ring section rings. -/

/- Lemma [Stacks 0HA5] (3): a scheme is a G-scheme if and only if some open
cover consists of G-scheme open subschemes. -/

/- Lemma [Stacks 0HA5] (4): every open subscheme of a G-scheme is a G-scheme. -/

