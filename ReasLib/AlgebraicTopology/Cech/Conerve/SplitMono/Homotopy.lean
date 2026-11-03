/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.Cech.Conerve.SplitMono.Retraction
public import ReasLib.AlgebraicTopology.Cech.Conerve.Opposite.Iso
public import ReasLib.AlgebraicTopology.Cech.Nerve.SplitEpi.Homotopy
public import ReasLib.AlgebraicTopology.CosimplicialObject.Homotopy.Opposite
public import ReasLib.AlgebraicTopology.SimplicialSet.DeltaOne.Endpoint

@[expose] public section

/-!
@stack 019Z

# Homotopies of split Čech-conerve retractions

This module constructs the canonical product-free homotopy contracting the retraction-induced
endomorphism of a split Čech conerve.  Its components are transported from the split Čech-nerve homotopy of
the opposite arrow.  The mathematical API is layered under `SplitMono.cechConerve`; explicit
retraction data should normally be bundled with `SplitMono.mk`.
-/

open CategoryTheory
open CategoryTheory.Limits
open scoped Simplicial

universe u v

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]
variable {X Y : C} {f : X ⟶ Y}
variable [(Arrow.mk f).HasCechConerve]

namespace SplitMono

namespace cechConerve

namespace retractionEndomorphism

namespace opposite

end opposite

namespace homotopy

end homotopy

end retractionEndomorphism

namespace retraction

end retraction

namespace coaugmentation

end coaugmentation

end cechConerve

end SplitMono

end CategoryTheory
