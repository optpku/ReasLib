/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Localization.Basis.Presentation
import StacksCheckRecall

@[expose] public section

/- Equation 18.30.7.1: finite coequalizer presentations by basis sheafified representables. -/
@[stacks 09Y7]
#check @CategoryTheory.GrothendieckTopology.Basis.finiteSheafPresentation

/- Equation 18.30.7.2: finite cokernel presentations by basis structure modules. -/

/- Lemma 18.30.7 (1): every set-valued sheaf is generated under filtered colimits by finite
basis coequalizer presentations. -/

/- Lemma 18.30.7 (2): every module sheaf is generated under filtered colimits by finite basis
cokernel presentations. -/

/- Sieve-saturated specializations remain available for Grothendieck-topology inputs. -/

