/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CotangentComplex.Vanishing
import StacksCheckRecall

/-!
# Vanishing of the cotangent complex

The André-Quillen complex `L_{B/A}` vanishes in `D(B)` for weakly étale maps,
flat epimorphisms, localizations, unramified flat maps, étale maps, filtered
colimits of vanishing maps, and (strict) henselizations of local rings of `A`.
-/

open Algebra.CotangentComplex
open CategoryTheory
open CategoryTheory.Limits

universe u

/- Lemma 92.8.4 (1). The cotangent complex `L_{B/A}` vanishes in `D(B)` if
`A → B` and `B ⊗[A] B → B` are flat, i.e., if `Algebra.WeaklyEtale A B`. -/

/- Lemma 92.8.4 (2). The cotangent complex `L_{B/A}` vanishes in `D(B)` if
`A → B` is a flat epimorphism of rings. -/

/- Lemma 92.8.4 (3). The cotangent complex `L_{B/A}` vanishes in `D(B)` if
`B = S⁻¹A` for a multiplicative subset `S ⊆ A`. -/

/- Lemma 92.8.4 (4). The cotangent complex `L_{B/A}` vanishes in `D(B)` if
`A → B` is unramified and flat. -/

/- Lemma 92.8.4 (5). The cotangent complex `L_{B/A}` vanishes in `D(B)` if
`A → B` is étale. -/

/- Lemma 92.8.4 (6). The cotangent complex of a filtered colimit of ring maps
vanishes in the derived category of the colimit if each stagewise cotangent
complex `L_{S i / R i}` vanishes. -/

/- Lemma 92.8.4 (7). The cotangent complex `L_{B/A}` vanishes in `D(B)` if `B`
is a henselization of a local ring of `A`. -/

/- Lemma 92.8.4 (8). The cotangent complex `L_{B/A}` vanishes in `D(B)` if `B`
is a strict henselization of a local ring of `A`. -/

