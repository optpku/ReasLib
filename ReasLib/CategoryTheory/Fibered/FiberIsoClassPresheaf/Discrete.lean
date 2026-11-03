/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.FiberIsoClassPresheaf.Basic
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Fibers
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.FiberObject.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Isomorphism classes in discrete fibers

For a discrete fibration, every fiber is a discrete category. Consequently its set of
isomorphism classes is canonically identified with its type of objects. This file packages those
fiberwise identifications as an isomorphism of presheaves.
-/

@[expose] public section

universe w u v uS vS

namespace CategoryTheory

open Opposite

variable {C : Type u} [Category.{v} C]

namespace Functor.IsDiscreteFibration

variable {S : Type uS} [Category.{vS} S]

namespace fiberClassesIso.hom

end fiberClassesIso.hom

namespace fiberClassesIso.inv

end fiberClassesIso.inv

namespace fiberClassesIso.ulift

end fiberClassesIso.ulift

end Functor.IsDiscreteFibration

end CategoryTheory
