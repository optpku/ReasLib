/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Colimit.Ring
public import ReasLib.RingTheory.DirectLimit.Comparison
public import ReasLib.RingTheory.RingHom.FlatModel
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Flat models at directed stages

This leaf records the source-system form of Lemma 10.168.1 (2).  It depends
only on a chosen ring direct limit, rather than on the stronger finite-type
approximation package.  The reusable square and comparison data are packaged
by `RingHom.FlatModel`.

@stack 02JO
-/

universe uR uS uI uStageR uStageS uM uStageM

namespace Ring.DirectLimit

namespace FlatModel

end FlatModel

end Ring.DirectLimit
