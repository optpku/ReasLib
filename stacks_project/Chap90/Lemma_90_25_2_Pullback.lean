/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Groupoid.KernelPair

public section

open CategoryTheory
open scoped BasedFunctor

universe u v w

/- The relation functor of the kernel-pair groupoid consists of pairs of elements with
vertical isomorphisms between their images. -/

