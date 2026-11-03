/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk.Exact
import Mathlib.Tactic.CrossRefAttribute

/-!
# Global generators detected on stalks

The concrete owner is the submodule spanned by the germs of a family of global sections.  The
main API identifies this span with the range of the corresponding free-sheaf morphism and hence
detects global generation stalkwise.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace SheafOfModules.GeneratingSections

variable {Z : TopCat.{u}} {𝒪 : Z.Sheaf RingCat.{u}}
variable {ℱ : SheafOfModules 𝒪} {I : Type u}

namespace CommRing

variable {𝒪 : Z.Sheaf CommRingCat.{u}}
variable {ℱ : SheafOfModules (TopCat.Sheaf.ringSheafOfComm 𝒪)} {I : Type u}

end CommRing

end SheafOfModules.GeneratingSections

namespace SheafOfModules.Free

variable {Z : TopCat.{u}}

end SheafOfModules.Free
