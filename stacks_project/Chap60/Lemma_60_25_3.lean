/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Kaehler.DeRham.Connection.Inseparable
import StacksCheckRecall

public section

open CategoryTheory
open DPPolynomial.DeRham

universe u

/- Lemma 60.25.3. The completed inseparable comparison admits one reverse map with
both composites homotopic to multiplication by p. Taking B to be the uncompleted
polynomial divided-power envelope makes its completion the ring D of the source. -/

