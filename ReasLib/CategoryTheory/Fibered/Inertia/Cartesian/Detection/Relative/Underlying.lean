/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Basic
public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Map.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Section.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.ToInertia.Construction

/-!
# Underlying detection for relative inertia

This leaf owns the generic lift and strong-cartesianness criteria for relative inertia. The
based-cartesian closure corollaries live in the sibling `Based` leaf.
-/

@[expose] public section

universe u v uS vS uT vT

namespace CategoryTheory

namespace RelativeInertia.Detection

variable {C : Type u} [Category.{v} C]
variable {S : Type uS} [Category.{vS} S]
variable {T : Type uT} [Category.{vT} T]

namespace HomLift

end HomLift

namespace StronglyCartesian

end StronglyCartesian

end RelativeInertia.Detection

end CategoryTheory
