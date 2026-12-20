/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.Domain

/-!
# Nonempty coordinate domains of proper saddle kernels

Properness of an extended-real saddle kernel gives a point in its saddle
domain, which is the product of the two coordinate domains. Projecting that
point onto each coordinate shows that both coordinate domains are nonempty.
-/

@[expose] public section

namespace Bifunction

/-- The first coordinate domain of a proper saddle kernel is nonempty. -/
theorem saddleFirstDomain_nonempty {U X : Type*} (K : U → X → EReal)
    (hK : IsProperSaddleFunction K) : (saddleFirstDomain K).Nonempty := by
  obtain ⟨⟨u, x⟩, hux⟩ := Set.nonempty_iff_ne_empty.mpr hK
  exact ⟨u, (Set.mem_prod.mp hux).1⟩

/-- The second coordinate domain of a proper saddle kernel is nonempty. -/
theorem saddleSecondDomain_nonempty {U X : Type*} (K : U → X → EReal)
    (hK : IsProperSaddleFunction K) : (saddleSecondDomain K).Nonempty := by
  obtain ⟨⟨u, x⟩, hux⟩ := Set.nonempty_iff_ne_empty.mpr hK
  exact ⟨x, (Set.mem_prod.mp hux).2⟩

end Bifunction
