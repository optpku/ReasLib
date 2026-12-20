/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Siyuan Shao, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.SupportFunction.Coordinate
public import ReasLib.Analysis.Convex.Conjugate.Envelope
public import ReasLib.Analysis.Convex.RecessionFunction
public import ReasLib.Analysis.Convex.RecessionFunction.Lineality
import ReasLib.Analysis.Convex.Conjugate.Homogeneity
import ReasLib.Analysis.Convex.EpigraphHull.Recession
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import ReasLib.Topology.Semicontinuity.EReal

/-!
# Support of effective domains and recession of conjugates

The recession function of a proper convex function's Fenchel conjugate is the
support function of the primal effective domain, or equivalently of its closure.
It is proper convex and positively homogeneous, and its epigraph is the
recession cone of the conjugate's epigraph. For closed proper convex functions,
biconjugation gives the converse formula for the support of the dual domain.
The module also relates recession linearity and ray invariance to the geometry
of these domains.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Sections 13, 16, and 21.
-/

public section

namespace ERealConvex

private theorem effectiveDomain_univ_eq {n : ℕ} (f : (Fin n → ℝ) → EReal) :
    effectiveDomain Set.univ f = effective_domain f := by
  rw [effectiveDomain_eq]
  ext x
  simp [effective_domain]

/-- A real bound on the directional dot products over the effective domain of a proper
convex function bounds the increments of its Fenchel conjugate in the same direction. -/
private lemma fenchelConjugate_increment_le_of_domain_bound {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (hf : ProperConvexFunctionOn Set.univ f)
    {y : Fin n → ℝ} {μ : ℝ} (hxy : ∀ x ∈ effective_domain f, dotProduct x y ≤ μ) :
    ∀ p ∈ effective_domain (fenchelConjugate f),
      fenchelConjugate f (p + y) - fenchelConjugate f p ≤ (μ : EReal) := by
  classical
  intro p hp
  have hfStar := proper_fenchelConjugate_of_proper n hf
  have hbot : fenchelConjugate f p ≠ ⊥ := hfStar.2.2 p (Set.mem_univ p)
  have htop : fenchelConjugate f p ≠ ⊤ := ne_of_lt hp
  apply (EReal.sub_le_iff_le_add (Or.inl hbot) (Or.inl htop)).2
  rw [fenchelConjugate_eq_iSup n f (p + y)]
  refine iSup_le fun x => ?_
  by_cases hx : x ∈ effective_domain f
  · have hterm : ((dotProduct x p : ℝ) : EReal) - f x ≤ fenchelConjugate f p :=
      le_sSup ⟨x, rfl⟩
    have hdir : ((dotProduct x y : ℝ) : EReal) ≤ (μ : EReal) := EReal.coe_le_coe_iff.2 (hxy x hx)
    calc
      ((dotProduct x (p + y) : ℝ) : EReal) - f x =
          (((dotProduct x p : ℝ) : EReal) - f x) + ((dotProduct x y : ℝ) : EReal) := by
        simp [dotProduct_add, sub_eq_add_neg, add_left_comm, add_comm]
      _ ≤ fenchelConjugate f p + (μ : EReal) := add_le_add hterm hdir
      _ = (μ : EReal) + fenchelConjugate f p := add_comm _ _
  · have hx_top : f x = (⊤ : EReal) := by
      by_contra hne
      exact hx (lt_top_iff_ne_top.2 hne)
    simp [hx_top]

/-- For a proper convex function on a finite real coordinate space, the support function
of its effective domain is the recession function of its Fenchel conjugate. -/
theorem support_domain_eq_recession_conjugate {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hf : ProperConvexFunctionOn Set.univ f) :
    SupportFunction.coordinate (effective_domain f) =
      recessionFunctionEReal (fenchelConjugate f) := by
  classical
  funext y
  apply EReal.eq_of_forall_le_coe_iff
  intro μ
  constructor
  · intro hsup
    have hxy := (SupportFunction.coordinate_le_coe_iff _ y μ).1 hsup
    exact (recessionFunctionEReal_le_iff _ y μ).2
      (fenchelConjugate_increment_le_of_domain_bound f hf hxy)
  · intro hrec
    have hdiff := (recessionFunctionEReal_le_iff _ y μ).1 hrec
    -- Use the epigraph of `f*` and the fact that the bound holds at every base point in `dom f*`.
    let fStar : (Fin n → Real) → EReal := fenchelConjugate f
    -- Unfold the epigraph of `f*` as an intersection of epigraphs of its affine pieces.
    let hPiece : (Fin n → Real) → (Fin n → Real) → EReal :=
      fun x xStar => ((dotProduct x xStar : Real) : EReal) - f x
    have hepigraph :
        epigraph (Set.univ : Set (Fin n → Real)) fStar =
          ⋂ x : Fin n → Real, epigraph (Set.univ : Set (Fin n → Real)) (hPiece x) := by
      -- `f*` is the pointwise supremum of the affine pieces `hPiece x`.
      have hsup :
          (fun xStar : Fin n → Real => iSup (fun x : Fin n → Real => hPiece x xStar)) =
            fStar := by
        funext xStar
        simp [fenchelConjugate_eq_iSup, fStar, hPiece]
      -- Convert epigraphs using `epigraph_iSup_eq_iInter_univ`.
      simpa [hsup] using
        (epigraph_iSup_eq_iInter_univ (f := fun x => hPiece x))
    -- A one-step bound at every `xStar ∈ dom f*` yields translation invariance of the epigraph.
    have hstep :
        ∀ {xStar : Fin n → Real} {α : Real},
          ((xStar, α) : (Fin n → Real) × Real) ∈ epigraph (Set.univ : Set (Fin n → Real)) fStar →
            ((xStar + y, α + μ) : (Fin n → Real) × Real) ∈
              epigraph (Set.univ : Set (Fin n → Real)) fStar := by
      intro xStar α hxepi
      have hxdom : xStar ∈ effectiveDomain (Set.univ : Set (Fin n → Real)) fStar := ⟨α, hxepi⟩
      have hsub : fStar (xStar + y) - fStar xStar ≤ (μ : EReal) := by
        simpa [fStar] using hdiff xStar (effectiveDomain_univ_eq fStar ▸ hxdom)
      have h1 : fStar xStar ≠ (⊥ : EReal) ∨ (μ : EReal) ≠ ⊤ := Or.inr (by simp)
      have h2 : fStar xStar ≠ (⊤ : EReal) ∨ (μ : EReal) ≠ ⊥ := Or.inr (by simp)
      have hadd : fStar (xStar + y) ≤ (μ : EReal) + fStar xStar :=
        (EReal.sub_le_iff_le_add h1 h2).1 hsub
      have hxle : fStar xStar ≤ (α : EReal) :=
        (mem_epigraph_univ_iff (f := fStar)).1 hxepi
      have : fStar (xStar + y) ≤ (μ : EReal) + (α : EReal) :=
        le_trans hadd (add_le_add_right hxle (μ : EReal))
      have : fStar (xStar + y) ≤ ((α + μ : Real) : EReal) := by
        simpa [add_assoc, add_comm, add_left_comm] using this
      exact (mem_epigraph_univ_iff (f := fStar)).2 this
    -- Choose a basepoint in `epi f*` and iterate the translation.
    have hfStar :
        ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) fStar :=
      by simpa [fStar] using (proper_fenchelConjugate_of_proper (n := n) (f := f) hf)
    rcases hfStar.2.1 with ⟨⟨x0, α0⟩, hx0epi⟩
    have hx0_all :
        ∀ m : ℕ,
          ((x0 + m • y, α0 + (m : Real) * μ) : (Fin n → Real) × Real) ∈
            epigraph (Set.univ : Set (Fin n → Real)) fStar := by
      intro m
      induction m with
      | zero =>
          simpa using hx0epi
      | succ m ih =>
          have hnext := hstep (xStar := x0 + m • y) (α := α0 + (m : Real) * μ) ih
          -- Simplify the successor expressions.
          simpa [succ_nsmul, Nat.cast_succ, add_assoc, add_left_comm, add_comm, add_mul, mul_add] using hnext
    -- Deduce `⟪x,y⟫ ≤ μ` for every `x ∈ dom f`.
    have hxy :
        ∀ x ∈ effective_domain f, (dotProduct x y : Real) ≤ μ := by
      intro x hx
      have hx_ne_top : f x ≠ (⊤ : EReal) :=
        ne_of_lt hx
      have hx_ne_bot : f x ≠ (⊥ : EReal) := hf.2.2 x (by simp)
      set fx : Real := (f x).toReal
      have hfx : (fx : EReal) = f x := by
        simpa [fx] using (EReal.coe_toReal (x := f x) hx_ne_top hx_ne_bot)
      -- Extract the pointwise inequalities along the translated epigraph points.
      have hx_piece :
          ∀ m : ℕ,
            hPiece x (x0 + m • y) ≤ ((α0 + (m : Real) * μ : Real) : EReal) := by
        intro m
        have hx0m_epi :
            ((x0 + m • y, α0 + (m : Real) * μ) : (Fin n → Real) × Real) ∈
              ⋂ z : Fin n → Real, epigraph (Set.univ : Set (Fin n → Real)) (hPiece z) := by
          simpa [hepigraph] using (hx0_all m)
        have hx0m_x :
            ((x0 + m • y, α0 + (m : Real) * μ) : (Fin n → Real) × Real) ∈
              epigraph (Set.univ : Set (Fin n → Real)) (hPiece x) :=
          (Set.mem_iInter.1 hx0m_epi) x
        exact (mem_epigraph_univ_iff (f := hPiece x)).1 hx0m_x
      -- Convert the epigraph inequalities into real inequalities.
      have hx_real :
          ∀ m : ℕ,
            dotProduct x (x0 + m • y) - fx ≤ α0 + (m : Real) * μ := by
        intro m
        have : ((dotProduct x (x0 + m • y) - fx : Real) : EReal) ≤ ((α0 + (m : Real) * μ : Real) : EReal) := by
          simpa [hPiece, hfx, EReal.coe_sub] using hx_piece m
        exact (EReal.coe_le_coe_iff.1 this)
      -- If `⟪x,y⟫ > μ`, the affine inequality fails for large translates.
      by_contra hle
      have hlt : μ < dotProduct x y := lt_of_not_ge hle
      set δ : Real := dotProduct x y - μ
      have hδpos : 0 < δ := sub_pos.2 hlt
      have hδne : δ ≠ 0 := ne_of_gt hδpos
      set K : Real := α0 - (dotProduct x x0 - fx)
      -- From each epigraph inequality, get `(m:ℝ) * δ ≤ K`.
      have hK : ∀ m : ℕ, (m : Real) * δ ≤ K := by
        intro m
        have hm :
            dotProduct x x0 + (m : Real) * dotProduct x y - fx ≤ α0 + (m : Real) * μ := by
          have hdot :
              dotProduct x (x0 + m • y) =
                dotProduct x x0 + (m : Real) * dotProduct x y := by
            calc
              dotProduct x (x0 + m • y) = dotProduct x x0 + dotProduct x (m • y) :=
                dotProduct_add x x0 (m • y)
              _ = dotProduct x x0 + (m : Real) * dotProduct x y := by
                rw [dotProduct_smul, nsmul_eq_mul]
          -- Rewrite `hx_real m` using `hdot`.
          have hm0 := hx_real m
          rw [hdot] at hm0
          simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hm0
        have hm' :
            (dotProduct x x0 + (m : Real) * dotProduct x y - fx) - (dotProduct x x0 - fx) ≤
              (α0 + (m : Real) * μ) - (dotProduct x x0 - fx) :=
          sub_le_sub_right hm (dotProduct x x0 - fx)
        have hm'' : (m : Real) * dotProduct x y ≤ K + (m : Real) * μ := by
          have hlhs :
              (dotProduct x x0 + (m : Real) * dotProduct x y - fx) - (dotProduct x x0 - fx) =
                (m : Real) * dotProduct x y := by ring
          have hrhs :
              (α0 + (m : Real) * μ) - (dotProduct x x0 - fx) = K + (m : Real) * μ := by
            simp [K]
            ring
          simpa [hlhs, hrhs] using hm'
        have hm''' :
            (m : Real) * dotProduct x y - (m : Real) * μ ≤ K := by
          have hm4 :
              (m : Real) * dotProduct x y - (m : Real) * μ ≤ (K + (m : Real) * μ) - (m : Real) * μ :=
            sub_le_sub_right hm'' ((m : Real) * μ)
          simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hm4
        -- Rewrite the left-hand side as `(m:ℝ) * δ`.
        simpa [δ, mul_sub] using hm'''
      -- Choose `m` with `K < (m:ℝ) * δ` and contradict `hK m`.
      rcases exists_nat_gt (K / δ) with ⟨m, hmgt⟩
      have hmul : (K / δ) * δ < (m : Real) * δ := mul_lt_mul_of_pos_right hmgt hδpos
      have hKlt : K < (m : Real) * δ := by
        -- `K = (K/δ) * δ` since `δ ≠ 0`.
        have : (K / δ) * δ = K := by
          field_simp [hδne]
        simpa [this] using hmul
      have : ¬ (m : Real) * δ ≤ K := not_le_of_gt hKlt
      exact this (hK m)
    exact (SupportFunction.coordinate_le_coe_iff _ y μ).2 hxy

/-- The recession function of the Fenchel conjugate of a proper convex function on a
finite real coordinate space is proper convex and positively homogeneous. -/
theorem recession_conjugate_proper_posHom {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hf : ProperConvexFunctionOn Set.univ f) :
    ProperConvexFunctionOn Set.univ (recessionFunctionEReal (fenchelConjugate f)) ∧
      PositivelyHomogeneous (recessionFunctionEReal (fenchelConjugate f)) := by
  rw [← support_domain_eq_recession_conjugate f hf, ← effectiveDomain_univ_eq_effective_domain]
  exact (SupportFunction.coordinate_closedProperConvex_posHom _
    (properConvexFunctionOn_effectiveDomain_nonempty hf) (effectiveDomain_convex hf.1)).2

/-- The real ray recession cone of the epigraph of a proper convex function's Fenchel
conjugate is the epigraph of the conjugate's recession function. -/
theorem recessionCone_epigraph_conjugate {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hf : ProperConvexFunctionOn Set.univ f) :
    Set.rayRecessionCone ℝ (epigraph Set.univ (fenchelConjugate f)) =
      epigraph Set.univ (recessionFunctionEReal (fenchelConjugate f)) := by
  have hproper := proper_fenchelConjugate_of_proper n hf
  exact rayRecessionCone_epigraph_eq_epigraph_k
    (f := fun _ : Fin 1 => fenchelConjugate f) (k := recessionFunctionEReal (fenchelConjugate f))
    (fun _ => convex_epigraph_of_convexFunctionOn hproper.1) (fun _ => hproper)
    (fun _ => recessionFunctionEReal_eq_sSup_unrestricted (fenchelConjugate f)) 0

/-- For a closed proper convex function on a finite real coordinate space, the support
function of the effective domain of its Fenchel conjugate is its recession function. -/
theorem support_domain_conjugate_eq_recession {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hf : ProperConvexFunctionOn Set.univ f) (hclosed : ERealFunction.ClosedConvexFunction f) :
    SupportFunction.coordinate (effective_domain (fenchelConjugate f)) =
      recessionFunctionEReal f := by
  have hbiconj := fenchelConjugate_biconjugate_eq_of_closedConvex n f hclosed.2 hclosed.1
    (fun x => hf.2.2 x (Set.mem_univ x))
  rw [support_domain_eq_recession_conjugate _ (proper_fenchelConjugate_of_proper n hf), hbiconj]

/-- A direction belongs to the recession linearity space of the Fenchel conjugate of a proper
convex function exactly when the support of the primal effective domain is finite and symmetric there. -/
theorem mem_recessionLinearitySpace_fenchelConjugate_iff {n : Nat}
    (f : (Fin n → Real) → EReal) (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f)
    (y : Fin n → Real) :
    y ∈ ERealFunction.recessionLinearitySpace (ERealConvex.fenchelConjugate f) ↔
      SupportFunction.coordinate (effective_domain f) y ≠ ⊤ ∧
        (-(SupportFunction.coordinate (effective_domain f) (-y)) =
          SupportFunction.coordinate (effective_domain f) y) := by
  rw [ERealFunction.mem_recessionLinearitySpace_iff, support_domain_eq_recession_conjugate f hf]

/-- The recession function of the Fenchel conjugate of a proper convex function equals
the coordinate support of the closure of its effective domain. -/
theorem recession_conjugate_eq_support_domain_closure {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hf : ProperConvexFunctionOn Set.univ f) :
    recessionFunctionEReal (fenchelConjugate f) =
      SupportFunction.coordinate (closure (effectiveDomain Set.univ f)) := by
  rw [← support_domain_eq_recession_conjugate f hf, effectiveDomain_univ_eq_effective_domain]
  funext p
  exact (SupportFunction.coordinate_closure _ p).symm

/-- If a closed proper convex function is constant along the ray
direction `d`, then every point of the effective domain of its conjugate is orthogonal to `d`. -/
theorem dotProduct_eq_zero_on_domain_of_ray_const
    {n : ℕ}
    (g : (Fin n → ℝ) → EReal)
    (hgProper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) g)
    (hgClosed : IsClosed {p : (Fin n → ℝ) × ℝ | g p.1 ≤ (p.2 : EReal)})
    (d : Fin n → ℝ)
    (hConst :
      ∀ x : Fin n → ℝ, ∀ t : ℝ, 0 ≤ t → g (x + t • d) = g x) :
    ∀ xStar ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fenchelConjugate g),
      dotProduct xStar d = 0 := by
  have hclosedConv : ERealFunction.ClosedConvexFunction g :=
    ⟨hgProper.1, (lowerSemicontinuous_iff_isClosed_real_epigraph g).2 hgClosed⟩
  have hsupport := support_domain_conjugate_eq_recession g hgProper hclosedConv
  have hle (v : Fin n → ℝ) (hv : ∀ x, g (x + v) = g x) :
      ∀ p ∈ effective_domain (fenchelConjugate g), dotProduct p v ≤ 0 := by
    have hrec : v ∈ recessionConeEReal g :=
      (mem_recessionConeEReal_iff g v).2 fun x _ => EReal.sub_nonpos.mpr (hv x).le
    apply (SupportFunction.coordinate_le_coe_iff _ v 0).1
    rw [hsupport, EReal.coe_zero]
    exact (recessionFunctionEReal_le_iff g v 0).2 ((mem_recessionConeEReal_iff g v).1 hrec)
  intro xStar hxStar
  rw [effectiveDomain_univ_eq_effective_domain] at hxStar
  have hforward := hle d (fun x => by simpa using hConst x 1 (by norm_num)) xStar hxStar
  have hbackward := hle (-d) (fun x => by
    simpa [add_assoc] using (hConst (x + -d) 1 (by norm_num)).symm) xStar hxStar
  exact le_antisymm hforward (by simpa using hbackward)

end ERealConvex
