/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent.Closure
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent
import StacksCheckRecall

@[expose] public section

/-!
# Closure properties of coherent module sheaves

The reusable statements are owned on arbitrary ringed sites.  This chapter entry records their
specialization to a ringed space and the resulting weak Serre category.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open AlgebraicGeometry

universe u

variable (X : RingedSpace.{u})

/- Lemma 17.12.4 (01BY) (1): a finite-type submodule of a coherent module sheaf is coherent. -/

/- Lemma 17.12.4 (01BY) (2): the kernel of a map from a finite-type module sheaf to a coherent
module sheaf is of finite type. -/

/- Lemma 17.12.4 (01BY) (3), kernel clause: coherent module sheaves are closed under
kernels. -/

/- Lemma 17.12.4 (01BY) (3), cokernel clause: coherent module sheaves are closed under
cokernels. -/

/- Lemma 17.12.4 (01BY) (4), middle-term clause: in a short exact sequence, coherence of the
outer terms implies coherence of the middle term. -/

/- Lemma 17.12.4 (01BY) (4), left-term clause: in a short exact sequence, coherence of the
middle and right terms implies coherence of the left term. -/

/- Lemma 17.12.4 (01BY) (4), right-term clause: in a short exact sequence, coherence of the
left and middle terms implies coherence of the right term. -/

/- Lemma 17.12.4 (01BY) (5): coherent module sheaves form a weak Serre class. -/

/- Lemma 17.12.4 (01BY), consequence: the category of coherent `𝒪_X`-modules is abelian. -/

/- Lemma 17.12.4 (01BY), consequence: the inclusion of coherent module sheaves into all module
sheaves is exact. -/

