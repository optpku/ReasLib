/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap10.Remark_10_28_13.BasicModel
import StacksCheckRecall

@[expose] public section

/-!
# Remark 10.28.13

@stack 05KJ

An explicit local quotient ring can have every prime ideal countably generated while admitting
an ideal which is not countably generated.
-/

universe u v

section

variable (k : Type u) [Field k] (T : Type v)

@[stacks 05KJ "explicit quotient-ring model"]
#check @remark102813Ring

@[stacks 05KJ "distinguished non-countably-generated ideal"]
#check @remark102813BadIdeal

end
