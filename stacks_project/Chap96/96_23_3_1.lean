/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Cech.SpectralSequence.Terminal
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe z w v u

/- 96.23.3.1: specialize to C = X.total, J = X.associatedTopology τ, and the
source atlas object x. For τ étale or fppf, the source establishes local
surjectivity of h_x ⟶ * using a smooth surjective atlas. The sheaf h_{x,p}
is the (p+1)-fold product of the sheafified representable h_x. For every
abelian sheaf F, the first-quadrant spectral sequence has
E₁^{p,q} = H^q(h_{x,p}, F) and converges to H^{p+q}(𝒳_τ, F). -/

