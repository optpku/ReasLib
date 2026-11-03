/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Hom.Construction

/-!
# Computations for morphisms of readable pseudopullback cones

This leaf contains the reduction, reconstruction, compatibility, and extensionality API for the
readable cone constructors and projections. Consumers that only need the underlying apex and leg
cells can import `Hom.Basic`; consumers constructing cells import `Hom.Construction`.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans

universe w v u

namespace CategoryTheory

open Bicategory

namespace Bicategory.PseudoPullbackCone

variable {B : Type u} [Bicategory.{w, v} B]
variable {x y z : B} {f : x ⟶ z} {g : y ⟶ z}

end Bicategory.PseudoPullbackCone

end CategoryTheory
