/-
Project repository: https://github.com/optpku/ReasLib
-/

module

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Xinyi Guo, Zaiwen Wen
-/

public import ReasLib.Analysis.Convex.FunctionOn
public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace.Coordinates
public import ReasLib.Topology.Semicontinuity.EReal

/-!
# Epigraphs in Euclidean coordinates

Appending a real height as the final Euclidean coordinate represents
the epigraph of an extended-real function on `ℝⁿ` as a subset of
`ℝⁿ⁺¹`. The vertical sections recover the original height inequality.
The embedding preserves convexity and transports closure, and lower
semicontinuity gives a closed embedded epigraph.

The coordinate equivalences also give formulas for adding a scaled
direction and for negating an embedded point.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Sections 7 and 8.
-/

/-- The encoded real height `μ` belongs to the vertical section of the embedded
Euclidean epigraph at the encoded base point `x` exactly when `f x ≤ (μ : EReal)`. -/
public theorem mem_euclidean_epigraph_section_iff {n : Nat} {f : (Fin n → Real) → EReal}
    (x : Fin n → Real) (μ : Real) :
    let C : Set (EuclideanSpace Real (Fin (n + 1))) :=
      (appendAffineEquiv n 1) ''
        ((fun p : (Fin n → Real) × Real =>
            ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm p.1,
              (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm
                (fun _ : Fin 1 => p.2))) ''
          epigraph (S := (Set.univ : Set (Fin n → Real))) f)
    let y : EuclideanSpace Real (Fin n) :=
      (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm x
    let z : EuclideanSpace Real (Fin 1) :=
      (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm (fun _ : Fin 1 => μ)
    let Cy : EuclideanSpace Real (Fin n) → Set (EuclideanSpace Real (Fin 1)) :=
      fun y => {z | appendAffineEquiv n 1 (y, z) ∈ C}
    z ∈ Cy y ↔ f x ≤ (μ : EReal) := by
  classical
  dsimp
  set C :
      Set (EuclideanSpace Real (Fin (n + 1))) :=
    (appendAffineEquiv n 1) ''
      ((fun p : (Fin n → Real) × Real =>
          ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm p.1,
            (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm
              (fun _ : Fin 1 => p.2))) ''
        epigraph (S := (Set.univ : Set (Fin n → Real))) f) with hC
  set y : EuclideanSpace Real (Fin n) :=
    (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm x with hy
  set z : EuclideanSpace Real (Fin 1) :=
    (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm (fun _ : Fin 1 => μ) with hz
  set Cy : EuclideanSpace Real (Fin n) → Set (EuclideanSpace Real (Fin 1)) :=
    fun y => {z | appendAffineEquiv n 1 (y, z) ∈ C} with hCy
  change z ∈ Cy y ↔ f x ≤ (μ : EReal)
  constructor
  · intro hzmem
    have hzmem' : appendAffineEquiv n 1 (y, z) ∈ C := hzmem
    have hzmem'' := hzmem'
    rw [hC] at hzmem''
    rcases hzmem'' with ⟨q, hq, hqeq⟩
    have hq' : q = (y, z) := (appendAffineEquiv n 1).injective hqeq
    subst hq'
    rcases hq with ⟨p, hp, hp_eq⟩
    have hp1 : p.1 = x := by
      have hp1' :
          (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm p.1 = y := by
        simpa using congrArg Prod.fst hp_eq
      apply (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm.injective
      simpa [hy] using hp1'
    have hp2 : p.2 = μ := by
      have hp2' :
          (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm (fun _ : Fin 1 => p.2) = z := by
        simpa using congrArg Prod.snd hp_eq
      have hp2'' :
          (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm (fun _ : Fin 1 => p.2) =
            (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm (fun _ : Fin 1 => μ) := by
        simpa [hz] using hp2'
      have hp2''' :
          (fun _ : Fin 1 => p.2) = (fun _ : Fin 1 => μ) := by
        exact (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm.injective hp2''
      have := congrArg (fun g : Fin 1 → Real => g 0) hp2'''
      simpa using this
    have hle : f p.1 ≤ (p.2 : EReal) := (mem_epigraph_univ_iff (f := f)).1 hp
    simpa [hp1, hp2] using hle
  · intro hle
    have hxmem : (x, μ) ∈ epigraph (Set.univ : Set (Fin n → Real)) f :=
      (mem_epigraph_univ_iff (f := f)).2 hle
    have hzmem' :
        (y, z) ∈
          (fun p : (Fin n → Real) × Real =>
              ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm p.1,
                (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm
                  (fun _ : Fin 1 => p.2))) ''
            epigraph (S := (Set.univ : Set (Fin n → Real))) f := by
      refine ⟨(x, μ), hxmem, ?_⟩
      simp [hy, hz]
    have hzmem : appendAffineEquiv n 1 (y, z) ∈ C := by
      refine ⟨(y, z), hzmem', rfl⟩
    exact hzmem

/-- The Euclidean epigraph encodes the base coordinates of each epigraph point and
appends its real height as the last coordinate. -/
@[expose] public noncomputable def euclideanEpigraph {n : Nat}
    (f : (Fin n → Real) → EReal) : Set (EuclideanSpace Real (Fin (n + 1))) :=
  (appendAffineEquiv n 1) ''
    ((fun p : (Fin n → Real) × Real =>
        ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm p.1,
          (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm
            (fun _ : Fin 1 => p.2))) ''
      epigraph (S := (Set.univ : Set (Fin n → Real))) f)

/-- An encoded pair lies in the Euclidean epigraph exactly when its real height
is at least the function value at its base point. -/
public theorem mem_euclidean_epigraph_iff {n : Nat} {f : (Fin n → Real) → EReal}
    (x : Fin n → Real) (μ : Real) :
    appendAffineEquiv n 1
        ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm x,
          (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm
            (fun _ : Fin 1 => μ)) ∈ euclideanEpigraph f ↔ f x ≤ (μ : EReal) := by
  exact mem_euclidean_epigraph_section_iff (f := f) x μ

/-- The Euclidean epigraph of a convex function is convex. -/
public theorem convex_embedded_epigraph {n : Nat} {f : (Fin n → Real) → EReal}
    (hf : ConvexFunction f) :
    let C : Set (EuclideanSpace Real (Fin (n + 1))) :=
      (appendAffineEquiv n 1) ''
        ((fun p : (Fin n → Real) × Real =>
            ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm p.1,
              (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm
                (fun _ : Fin 1 => p.2))) ''
          epigraph (S := (Set.univ : Set (Fin n → Real))) f)
    Convex ℝ C := by
  change Convex ℝ (euclideanEpigraph f)
  classical
  unfold euclideanEpigraph
  have hconv_epi :
      Convex ℝ (epigraph (Set.univ : Set (Fin n → Real)) f) := by
    simpa [ConvexFunction] using
      (convex_epigraph_of_convexFunctionOn (f := f) (hf := hf))
  let eN : (Fin n → Real) ≃ᵃ[Real] EuclideanSpace Real (Fin n) :=
    (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm.toLinearEquiv.toAffineEquiv
  let e1 : Real ≃ᵃ[Real] EuclideanSpace Real (Fin 1) :=
    ((ContinuousLinearEquiv.funUnique (ι := Fin 1) (R := Real) (M := Real)).symm.toLinearEquiv.trans
      (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm.toLinearEquiv).toAffineEquiv
  let g : (Fin n → Real) × Real ≃ᵃ[Real]
      (EuclideanSpace Real (Fin n) × EuclideanSpace Real (Fin 1)) :=
    AffineEquiv.prodCongr eN e1
  have hC_eq :
      ((fun p : (Fin n → Real) × Real =>
          ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm p.1,
            (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm
              (fun _ : Fin 1 => p.2))) ''
        epigraph (S := (Set.univ : Set (Fin n → Real))) f) =
        g '' epigraph (S := (Set.univ : Set (Fin n → Real))) f := by
    ext q; constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨p, hp, ?_⟩
      simp [g, eN, e1]
      rfl
    · rintro ⟨p, hp, rfl⟩
      refine ⟨p, hp, ?_⟩
      simp [g, eN, e1]
      rfl
  have hconv_g :
      Convex ℝ (g '' epigraph (S := (Set.univ : Set (Fin n → Real))) f) := by
    simpa using (Convex.affine_image (f := g.toAffineMap) hconv_epi)
  simpa [hC_eq] using!
    (Convex.affine_image (f := (appendAffineEquiv n 1).toAffineMap) hconv_g)

/-- The vertical section of the Euclidean epigraph at the encoded base point
contains a height exactly when its unique coordinate is at least the function value. -/
public theorem embedded_epigraph_section_mem_iff {n : Nat} {f : (Fin n → Real) → EReal}
    (x : Fin n → Real) :
    ∀ z : EuclideanSpace Real (Fin 1),
      appendAffineEquiv n 1
          ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm x, z) ∈ euclideanEpigraph f ↔
        f x ≤ ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1) z 0 : Real) : EReal) := by
  intro z
  let coords := EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)
  have hz : coords.symm (fun _ : Fin 1 => coords z 0) = z := by
    apply coords.injective
    rw [coords.apply_symm_apply]
    funext i
    rw [Subsingleton.elim i (0 : Fin 1)]
  have h := mem_euclidean_epigraph_iff (f := f) x (coords z 0)
  change appendAffineEquiv n 1
      ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm x,
        coords.symm (fun _ : Fin 1 => coords z 0)) ∈ euclideanEpigraph f ↔
    f x ≤ (coords z 0 : EReal) at h
  rwa [hz] at h

private noncomputable def epigraphCoordinateHomeomorph (n : Nat) :
    ((Fin n → Real) × Real) ≃ₜ EuclideanSpace Real (Fin (n + 1)) :=
  let base := (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm.toHomeomorph
  let height :=
    (ContinuousLinearEquiv.funUnique (ι := Fin 1) (R := Real) (M := Real)).symm.toHomeomorph.trans
      (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm.toHomeomorph
  (Homeomorph.prodCongr base height).trans
    (appendAffineEquiv n 1).toContinuousAffineEquiv.toHomeomorph

/-- An encoded point lies in the closure of the Euclidean epigraph exactly when
the corresponding base and real height lie in the closure of the product epigraph. -/
public theorem mem_closure_euclideanEpigraph_iff {n : Nat}
    {f : (Fin n → Real) → EReal} (x : Fin n → Real) (μ : Real) :
    appendAffineEquiv n 1
        ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm x,
          (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm
            (fun _ : Fin 1 => μ)) ∈ closure (euclideanEpigraph f) ↔
      (x, μ) ∈ closure (epigraph (Set.univ : Set (Fin n → Real)) f) := by
  let e := epigraphCoordinateHomeomorph n
  have himage : euclideanEpigraph f = e '' epigraph Set.univ f := by
    rw [euclideanEpigraph, Set.image_image]
    rfl
  change (x, μ) ∈ e ⁻¹' closure (euclideanEpigraph f) ↔
    (x, μ) ∈ closure (epigraph Set.univ f)
  rw [himage, ← e.image_closure, e.preimage_image]

/-- Equality of the closures of the Euclidean epigraphs implies equality of the
closures of the product epigraphs. -/
public theorem closure_epigraph_eq_of_embedded_closure_eq {n : Nat}
    {f g : (Fin n → Real) → EReal} :
    closure (euclideanEpigraph f) = closure (euclideanEpigraph g) →
      closure (epigraph (Set.univ : Set (Fin n → Real)) f) =
        closure (epigraph (Set.univ : Set (Fin n → Real)) g) := by
  intro hcl
  ext ⟨x, μ⟩
  rw [← mem_closure_euclideanEpigraph_iff (f := f) x μ, hcl,
    mem_closure_euclideanEpigraph_iff (f := g) x μ]

/-- The Euclidean epigraph of a lower semicontinuous function is closed. -/
public lemma closed_embedded_epigraph {n : Nat} {f : (Fin n → Real) → EReal}
    (hls : LowerSemicontinuous f) : IsClosed (euclideanEpigraph f) := by
  let e := epigraphCoordinateHomeomorph n
  have himage : euclideanEpigraph f = e '' epigraph Set.univ f := by
    rw [euclideanEpigraph, Set.image_image]
    rfl
  rw [himage, e.isClosed_image, epigraph_univ_eq_realEpigraph]
  exact hls.isClosed_real_epigraph

/-- The embedded epigraph map sends affine rays to affine rays. -/
public lemma embedded_epigraph_add_smul {n : Nat} :
    let eN : (Fin n → Real) ≃ᵃ[Real] EuclideanSpace Real (Fin n) :=
      (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm.toLinearEquiv.toAffineEquiv
    let e1 : Real ≃ᵃ[Real] EuclideanSpace Real (Fin 1) :=
      ((ContinuousLinearEquiv.funUnique (ι := Fin 1) (R := Real)
            (M := Real)).symm.toLinearEquiv.trans
          (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm.toLinearEquiv).toAffineEquiv
    let g : (Fin n → Real) × Real ≃ᵃ[Real]
        (EuclideanSpace Real (Fin n) × EuclideanSpace Real (Fin 1)) :=
      AffineEquiv.prodCongr eN e1
    let embed : (Fin n → Real) × Real → EuclideanSpace Real (Fin (n + 1)) :=
      fun p => appendAffineEquiv n 1 (g p)
    let dir : (Fin n → Real) × Real → EuclideanSpace Real (Fin (n + 1)) :=
      fun q => (appendAffineEquiv n 1).linear (g.linear q)
    ∀ p q : (Fin n → Real) × Real, ∀ t : Real,
      embed (p + t • q) = embed p + t • dir q := by
  classical
  intro eN e1 g embed dir p q t
  let A : (Fin n → Real) × Real →ᵃ[Real] EuclideanSpace Real (Fin (n + 1)) :=
    (appendAffineEquiv n 1).toAffineMap.comp g
  have hA : embed = (A : (Fin n → Real) × Real → EuclideanSpace Real (Fin (n + 1))) := rfl
  have hdir : dir = fun q => A.linear q := rfl
  have hmap :
      A (p + t • q) = A.linear (t • q) + A p := by
    simpa [vadd_eq_add, add_comm, add_left_comm, add_assoc] using (A.map_vadd p (t • q))
  calc
    embed (p + t • q) = A (p + t • q) := rfl
    _ = A.linear (t • q) + A p := hmap
    _ = t • A.linear q + A p := by
      simp [map_smul]
    _ = A p + t • A.linear q := by
      exact add_comm _ _
    _ = embed p + t • dir q := by
      rw [hA, hdir]

/-- Negating the base point and height negates their image under the Euclidean
epigraph embedding. -/
public lemma embedded_epigraph_neg {n : Nat} :
    let eN : (Fin n → Real) ≃ᵃ[Real] EuclideanSpace Real (Fin n) :=
      (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm.toLinearEquiv.toAffineEquiv
    let e1 : Real ≃ᵃ[Real] EuclideanSpace Real (Fin 1) :=
      ((ContinuousLinearEquiv.funUnique (ι := Fin 1) (R := Real) (M := Real)).symm.toLinearEquiv.trans
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm.toLinearEquiv).toAffineEquiv
    let g : (Fin n → Real) × Real ≃ᵃ[Real]
        (EuclideanSpace Real (Fin n) × EuclideanSpace Real (Fin 1)) :=
      AffineEquiv.prodCongr eN e1
    ∀ y : Fin n → Real, ∀ v : Real,
      (appendAffineEquiv n 1) (g (-y, -v)) = - (appendAffineEquiv n 1) (g (y, v)) := by
  classical
  intro eN e1 g y v
  have hlin_append :
      ∀ u, appendAffineEquiv n 1 u = (appendAffineEquiv n 1).linear u := by
    intro u
    have h := congrArg (fun f => f u) (appendAffineEquiv_eq_linear_toAffineEquiv n 1)
    simpa using h
  have hlin_g : ∀ u, g u = g.linear u := by
    intro u
    have hmap := g.map_vadd (0 : (Fin n → Real) × Real) u
    have h0 : g (0 : (Fin n → Real) × Real) = 0 := by
      simp [g, eN, e1]
    simpa [h0, vadd_eq_add] using hmap
  have hneg_lin : g.linear (-y, -v) = - g.linear (y, v) := by
    exact map_neg g.linear (y, v)
  calc
    appendAffineEquiv n 1 (g (-y, -v)) =
        (appendAffineEquiv n 1).linear (g.linear (-y, -v)) := by
      simp [hlin_append, hlin_g]
    _ = (appendAffineEquiv n 1).linear (- g.linear (y, v)) := by
      simp [hneg_lin]
    _ = - (appendAffineEquiv n 1).linear (g.linear (y, v)) := by
      simp
    _ = - (appendAffineEquiv n 1) (g (y, v)) := by
      simp [hlin_append, hlin_g]
