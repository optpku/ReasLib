/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Inertia.Functoriality.Computations.Action.Objects
public import ReasLib.CategoryTheory.Inertia.Functoriality.Computations.Action.TwoCell
public import ReasLib.CategoryTheory.Inertia.Functoriality.NatTrans.Whiskering

/-!
# Naturality computations for the ordinary inertia pseudofunctor

This leaf exposes packaged `2`-cell naturality, extensionality, and compatibility with the
forgetful functor and identity section. Local hom action readouts live in
`Computations.Action.LocalAction`.
-/

@[expose] public section

open CategoryTheory
open Bicategory
open scoped Bicategory

universe u v w

namespace CategoryTheory
namespace Inertia

namespace pseudofunctor

namespace forget

end forget

namespace identitySection

end identitySection

end pseudofunctor

end Inertia
end CategoryTheory
