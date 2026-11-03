/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.BeauvilleLaszlo
import StacksCheckRecall

/-!
# The Beauville-Laszlo Cech sequence

Lemma 15.91.6 identifies exactness of the Beauville-Laszlo Cech sequence with bijectivity of the
map on `f`-power torsion.  Its maps, short complex, glueing-pair predicate, and exactness criteria
are owned by `ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.BeauvilleLaszlo`.

@stack 0BNR
-/

-- The two explicit maps and their canonical short complex.
@[stacks 0BNR "the left map in the Cech sequence"]
#check @beauvilleLaszloCechLeftMap

@[stacks 0BNR "the right map in the Cech sequence"]
#check @beauvilleLaszloCechRightMap

-- Lemma 15.91.6: quotient compatibility makes the sequence right exact.

-- Lemma 15.91.6: left and middle exactness detect the two halves of torsion-map bijectivity.

-- Lemma 15.91.6: the combined glueing-pair criterion and its completion specialization.

