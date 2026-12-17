import ComplexFiberBundle.Geometry.Mabuchi.StripStrict
import ComplexFiberBundle.Geometry.Mabuchi.RoofAlex

noncomputable section
open Filter Set
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ}
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {Ω : Forms n Y} {u : Y → ℝ}

open Metric

/-- Strict positivity of the strip Levi form persists with all directions
taken simultaneously, by testing on a compact sphere. -/
theorem strict_mixed_near {T : Type} [TopologicalSpace T] {t : T}
    {L : T → Bilinear n}
    {B : T → (ℝ × Coord n) →L[ℝ] (ℝ × Coord n) →L[ℝ] ℝ}
    (hL : ContinuousAt L t) (hB : ContinuousAt B t)
    (h : ∀ (r s : ℝ) (w : Coord n), (r ≠ 0 ∨ s ≠ 0 ∨ w ≠ 0) →
      0 < 2 * L t w (Complex.I • w) + B t (r,w) (r,w) +
        B t (s,Complex.I • w) (s,Complex.I • w)) :
    ∀ᶠ y in 𝓝 t, ∀ (r s : ℝ) (w : Coord n), (r ≠ 0 ∨ s ≠ 0 ∨ w ≠ 0) →
      0 < 2 * L y w (Complex.I • w) + B y (r,w) (r,w) +
        B y (s,Complex.I • w) (s,Complex.I • w) := by
  let E := ℝ × ℝ × Coord n
  let F := fun p : T × E =>
    2 * L p.1 p.2.2.2 (Complex.I • p.2.2.2) +
      B p.1 (p.2.1,p.2.2.2) (p.2.1,p.2.2.2) +
      B p.1 (p.2.2.1,Complex.I • p.2.2.2) (p.2.2.1,Complex.I • p.2.2.2)
  let V := interior {p | 0 < F p}
  have hi : ({t} : Set T) ×ˢ sphere (0:E) 1 ⊆ V := by
    rintro ⟨t',a⟩ ⟨he,ha⟩
    change t' = t at he
    subst t'
    have hn : a.1 ≠ 0 ∨ a.2.1 ≠ 0 ∨ a.2.2 ≠ 0 := by
      by_contra! hc
      have hz : a = 0 := Prod.ext hc.1 (Prod.ext hc.2.1 hc.2.2)
      have hx : dist a 0 = 1 := ha
      simp [hz] at hx
    have hc : ContinuousAt (fun p : T × E => p.2.2.2) (t,a) :=
      continuousAt_snd.snd.snd
    have hJ := hc.const_smul Complex.I
    have hr : ContinuousAt (fun p : T × E => (p.2.1,p.2.2.2)) (t,a) :=
      continuousAt_snd.fst.prodMk_nhds hc
    have hs : ContinuousAt (fun p : T × E => (p.2.2.1,Complex.I • p.2.2.2)) (t,a) :=
      continuousAt_snd.snd.fst.prodMk_nhds hJ
    have h₁ : ContinuousAt (fun p : T × E => L p.1) (t,a) := hL.comp continuousAt_fst
    have h₂ : ContinuousAt (fun p : T × E => B p.1) (t,a) := hB.comp continuousAt_fst
    have hf : ContinuousAt F (t,a) :=
      ((continuousAt_const.mul ((h₁.clm_apply hc).clm_apply hJ)).add
        ((h₂.clm_apply hr).clm_apply hr)).add ((h₂.clm_apply hs).clm_apply hs)
    exact mem_interior_iff_mem_nhds.mpr (hf (Ioi_mem_nhds (h _ _ _ hn)))
  obtain ⟨O,W,ho,_,ht,hw,hp⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere (0:E) 1) isOpen_interior hi
  filter_upwards [ho.mem_nhds (ht (mem_singleton t))] with y hy
  intro r s w he
  let a : E := (r,s,w)
  have ha : a ≠ 0 := by
    intro e
    rcases he with h | h | h
    · exact h (congrArg Prod.fst e)
    · exact h (congrArg (fun v : E => v.2.1) e)
    · exact h (congrArg (fun v : E => v.2.2) e)
  let b := ‖a‖⁻¹
  have hq : b • a ∈ sphere (0:E) 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos
      (inv_pos.mpr (norm_pos_iff.mpr ha)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]
  have hz : 0 < F (y,b • a) := interior_subset
    (hp (show (y,b • a) ∈ O ×ˢ W from ⟨hy,hw hq⟩))
  have eq : F (y,b • a) = b^2 * F (y,a) := by
    change 2 * L y (b • w) (Complex.I • (b • w)) +
      B y (b • (r,w)) (b • (r,w)) +
      B y (b • s,Complex.I • (b • w)) (b • s,Complex.I • (b • w)) = _
    rw [smul_comm Complex.I b,show (b • s,b • (Complex.I • w)) = b • (s,Complex.I • w) from rfl]
    simp only [F,a,map_smul,smul_apply,smul_eq_mul]
    ring
  rw [eq] at hz
  exact pos_of_mul_pos_right hz (sq_nonneg _)

private theorem continuous_perturb {E F : Type} [TopologicalSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (p : E) (A B : F) :
    ContinuousAt (fun x : E × ℝ => A + (-x.2) • B) (p,0) :=
  continuousAt_const.add (continuousAt_snd.neg.smul continuousAt_const)

variable {F U : ℝ × Coord n → ℝ} {c : Patch n Y} {p : ℝ × Coord n}

/-- A strict lower test gives a smooth supporting polynomial with a
strict gap on the boundary of a smaller ball. -/
theorem strip_quadratic (hΩ : Kahler Ω) (hp : p ∈ Ioo (0:ℝ) 1 ×ˢ c.dom)
    (hd : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ F q)
    (hx : DifferentiableAt ℝ (fderiv ℝ F) p) (ht : IsLocalMax (F-U) p)
    (hm : StrictMixed Ω c F p) :
    ∃ (r : ℝ) (Q : ℝ × Coord n → ℝ), 0 < r ∧ closedBall p r ⊆ Ioo (0:ℝ) 1 ×ˢ c.dom ∧
      ContDiff ℝ ∞ Q ∧ Q p = U p ∧ (∀ q ∈ closedBall p r, Mixed Ω c Q q) ∧
      ∀ q ∈ sphere p r, Q q < U q := by
  let E := ℝ × Coord n
  let B := fun x : E × ℝ => fderiv ℝ (fderiv ℝ F) p + (-x.2) • alexForm E
  have hb : ContinuousAt B (p,0) := continuous_perturb p (fderiv ℝ (fderiv ℝ F) p) (alexForm E)
  have ha' : ContinuousAt (fun z : E => Ω c z.2) p :=
    ((hΩ.1 c).1.continuousOn.continuousAt (c.openDom.mem_nhds hp.2)).comp continuousAt_snd
  have ha : ContinuousAt (fun x : E × ℝ => Ω c x.1.2) (p,0) :=
    ContinuousAt.comp (f := Prod.fst) (g := fun z : E => Ω c z.2) ha' continuousAt_fst
  have hs := strict_mixed_near ha hb (by
    intro r s w h
    simpa only [B,neg_zero,add_apply,smul_apply,smul_eq_mul,zero_mul,add_zero] using hm r s w h)
  obtain ⟨V,hV,W,hW,h⟩ := mem_nhds_prod_iff.mp hs
  have h' : W ∈ 𝓝[>] (0:ℝ) := mem_nhdsWithin_of_mem_nhds hW
  obtain ⟨ε,hε,hε'⟩ := Filter.nonempty_of_mem (inter_mem h' self_mem_nhdsWithin)
  have hd' : DifferentiableOn ℝ F {q | DifferentiableAt ℝ F q} :=
    fun _ h => DifferentiableAt.differentiableWithinAt h
  have hq := quadratic_support (show {q | DifferentiableAt ℝ F q} ∈ 𝓝 p from hd)
    hd' hx (show 0 < ε from hε')
  let P := contactPoly F p (-ε)
  let Q := fun q => P q - (F p - U p)
  have hbdy : ∀ᶠ q in 𝓝 p, q ≠ p → Q q < U q := by
    have ht' : ∀ᶠ q in 𝓝 p, F q - U q ≤ F p - U p := ht
    filter_upwards [ht',eventually_nhdsWithin_iff.mp hq] with q htq hqp
    intro hn
    have hl : P q < F q := (hqp hn).1
    unfold Q
    linarith
  obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem ((isOpen_Ioo.prod c.openDom).mem_nhds hp) (inter_mem hV hbdy))
  refine ⟨r,Q,hr,fun q h => (hr' h).1,(contactPoly_smooth _ _ _).sub contDiff_const,
    by simp [Q,P,contactPoly_self],?_,?_⟩
  · intro q hqr
    have hh : StrictMixed Ω c P q := by
      intro a b w hw
      have hc := h (show (q,ε) ∈ V ×ˢ W from ⟨(hr' hqr).2.1,hε⟩) a b w hw
      simpa only [P,B,contactPoly_hessian,add_apply,smul_apply,smul_eq_mul] using hc
    have eq : fderiv ℝ Q = fderiv ℝ P := funext fun _ => fderiv_sub_const _
    unfold Mixed
    rw [eq]
    exact hh.mixed
  · intro q hqr
    apply (hr' (sphere_subset_closedBall hqr)).2.2
    intro e
    exact hr.ne (by simpa [e] using (mem_sphere.mp hqr))

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
