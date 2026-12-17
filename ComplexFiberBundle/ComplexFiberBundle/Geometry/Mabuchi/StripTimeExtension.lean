import ComplexFiberBundle.Geometry.Mabuchi.StripApproximationData
import ComplexFiberBundle.Geometry.Mabuchi.PositiveEndpoint
import ComplexFiberBundle.Geometry.Mabuchi.AubinMabuchi
import ComplexFiberBundle.Geometry.Mabuchi.SegmentExistence
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Set Topology
open scoped ContDiff Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
open MongeAmpere IntegralTransport PotentialConnection EndpointComparison

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open private secondChain from ComplexFiberBundle.Geometry.Mabuchi.LinearizedMongeAmpereSymmetry
open private cutoff_time from ComplexFiberBundle.Geometry.Mabuchi.SegmentExistence

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {Ω : Forms n Y} {W : ℝ → Y → ℝ}

/-- Straight spatial slices of a joint Hessian. -/
theorem strip_slice_hessian {F : ℝ × Coord n → ℝ} {t : ℝ} {z : Coord n}
    (hF : ContDiffAt ℝ ∞ F (t,z)) (a b : Coord n) :
    fderiv ℝ (fderiv ℝ (fun w => F (t,w))) z a b =
      fderiv ℝ (fderiv ℝ F) (t,z) (0,a) (0,b) := by
  let j := fun w : Coord n => (t,w)
  let L := ContinuousLinearMap.inr ℝ ℝ (Coord n)
  have hj : ContDiffAt ℝ ∞ j z := contDiffAt_const.prodMk contDiffAt_id
  have hL : fderiv ℝ j = fun _ => L := by
    funext x
    exact (hasFDerivAt_prodMk_right t x).fderiv
  change fderiv ℝ (fderiv ℝ (F ∘ j)) z a b = _
  rw [secondChain F j z hF hj,hL,fderiv_fun_const]
  change fderiv ℝ F (t,z) 0 + _ = _
  rw [map_zero,zero_add]
  rfl

theorem StrictMixed.slice_positive (c : Patch n Y) {t : ℝ} {z : Coord n}
    (hs : ContDiffAt ℝ ∞ (localPath c W) (t,z))
    (hp : StrictMixed Ω c (localPath c W) (t,z)) (v : Coord n) (hv : v ≠ 0) :
    0 < Ω c z v (Complex.I • v) + ddc (W t) c z v (Complex.I • v) := by
  have h := hp 0 0 v (Or.inr (Or.inr hv))
  let F := localPath c W
  have he (a b : Coord n) : fderiv ℝ (fderiv ℝ (W t ∘ c.param)) z a b =
      fderiv ℝ (fderiv ℝ F) (t,z) (0,a) (0,b) := strip_slice_hessian hs a b
  rw [ddc,smul_smul,Complex.I_mul_I,neg_one_smul,map_neg,he,he]
  change 0 < 2 * Ω c z v (Complex.I • v) + fderiv ℝ (fderiv ℝ F) (t,z) (0,v) (0,v) +
    fderiv ℝ (fderiv ℝ F) (t,z) (0,Complex.I • v) (0,Complex.I • v) at h
  linarith only [h]

private theorem spatial_jet_at {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → Coord n → E} {p : ℝ × Coord n} (hu : ContDiffAt ℝ ∞ (Function.uncurry u) p) :
    ContDiffAt ℝ ∞ (fun q : ℝ × Coord n => fderiv ℝ (u q.1) q.2) p := by
  refine ContDiffAt.fderiv (n := ∞) (f := fun q : ℝ × Coord n => u q.1)
    (g := Prod.snd) ?_ contDiffAt_snd (by simp)
  exact hu.comp (p,p.2) (f := fun q : (ℝ × Coord n) × Coord n => (q.1.1,q.2))
    (contDiffAt_fst.fst.prodMk contDiffAt_snd)

/-- The family of spatial complex Hessians is jointly smooth in time
and position. This assertion does not require positivity. -/
theorem strip_deformed_regular (hΩ : Kahler Ω) (hw : SmoothAlong (n := n) univ W) :
    Aubin.Regular (fun t => deformed Ω (1/2) (W t)) := by
  intro c
  have hd : ContDiffOn ℝ ∞ (fun p : ℝ × Coord n =>
      fderiv ℝ (fderiv ℝ (W p.1 ∘ c.param)) p.2) (univ ×ˢ c.dom) := by
    intro p hp
    have h₁ := spatial_jet_at (u := fun t => W t ∘ c.param)
      ((hw c).contDiffAt ((isOpen_univ.prod c.openDom).mem_nhds hp))
    exact (spatial_jet_at (u := fun t => fderiv ℝ (W t ∘ c.param)) h₁).contDiffWithinAt
  have hB : ContDiffOn ℝ ∞ (fun p : ℝ × Coord n => Ω c p.2) (univ ×ˢ c.dom) :=
    (hΩ.1 c).1.comp contDiffOn_snd (fun _ h => h.2)
  have hh (a b : Coord n) :=
    (hd.clm_apply (contDiffOn_const (c := a))).clm_apply (contDiffOn_const (c := b))
  apply contDiffOn_clm_apply.mpr
  intro a
  apply contDiffOn_clm_apply.mpr
  intro b
  have hs := ((hh b (Complex.I • a)).sub (hh a (Complex.I • b))).div_const (2:ℝ)
  have hu := (hB.clm_apply (contDiffOn_const (c := a))).clm_apply (contDiffOn_const (c := b))
  exact (hu.add hs).congr (fun p hp => deformed_half Ω (W p.1) c hp.2 a b)

private theorem spatial_positive_near {A : ℝ × Coord n → Bilinear n} {p : ℝ × Coord n}
    (hA : ContinuousAt A p) (h : ∀ a : Coord n, a ≠ 0 → 0 < A p a (Complex.I • a)) :
    ∀ᶠ q in 𝓝 p, ∀ a : Coord n, a ≠ 0 → 0 < A q a (Complex.I • a) := by
  let F := fun q : (ℝ × Coord n) × Coord n => A q.1 q.2 (Complex.I • q.2)
  have hi : ({p} : Set (ℝ × Coord n)) ×ˢ Metric.sphere 0 1 ⊆ interior {q | 0 < F q} := by
    rintro ⟨q,a⟩ ⟨hq,ha⟩
    change q = p at hq
    subst q
    have hn : a ≠ 0 := by
      intro e
      have he : dist a 0 = 1 := ha
      simp [e] at he
    have hB : ContinuousAt (fun q : (ℝ × Coord n) × Coord n => A q.1) (p,a) :=
      hA.comp continuousAt_fst
    have hf : ContinuousAt F (p,a) := (hB.clm_apply continuousAt_snd).clm_apply
      (continuousAt_snd.const_smul Complex.I)
    exact mem_interior_iff_mem_nhds.mpr (hf (Ioi_mem_nhds (h a hn)))
  obtain ⟨U,V,ho,_,hp,hv,hu⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere (0:Coord n) 1) isOpen_interior hi
  filter_upwards [ho.mem_nhds (hp (mem_singleton p))] with q hq
  intro a ha
  let r := ‖a‖⁻¹
  have hr : r • a ∈ Metric.sphere 0 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr
      (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]
  have hv' : 0 < F (q,r • a) :=
    interior_subset (hu (show (q,r • a) ∈ U ×ˢ V from ⟨hq,hv hr⟩))
  have e : F (q,r • a) = r ^ 2 * A q a (Complex.I • a) := by
    simp only [F,smul_comm Complex.I r,map_smul,smul_apply,smul_eq_mul]
    ring
  rw [e] at hv'
  exact pos_of_mul_pos_right hv' (sq_nonneg _)

variable [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [CompactSpace Y]

/-- The open neighborhood is uniform over the whole compact fiber.
Only spatial positivity will be needed outside the closed strip. -/
theorem strip_positive_time (hΩ : Kahler Ω)
    (hw : SmoothAlong (n := n) univ W)
    (hp : ∀ (c : Patch n Y) p, p ∈ Icc (0:ℝ) 1 ×ˢ c.dom →
      StrictMixed Ω c (localPath c W) p) :
    ∃ S : Set ℝ, IsOpen S ∧ Icc (0:ℝ) 1 ⊆ S ∧
      ∀ t ∈ S, Kahler (deformed Ω (1/2) (W t)) := by
  let ρ := fun t => deformed Ω (1/2) (W t)
  have hr : Aubin.Regular ρ := strip_deformed_regular hΩ hw
  let G := {p : ℝ × Y | ∃ (c : Patch n Y) (z : Coord n), z ∈ c.dom ∧ c.param z = p.2 ∧
    ∀ a : Coord n, a ≠ 0 → 0 < ρ p.1 c z a (Complex.I • a)}
  have hi : Icc (0:ℝ) 1 ×ˢ (univ : Set Y) ⊆ interior G := by
    rintro ⟨t,y⟩ ⟨ht,_⟩
    obtain ⟨c,hy⟩ := patchCover (n := n) y
    let z := reader c y
    obtain ⟨hz,_,hd⟩ := readSpec c hy
    have hp' (a : Coord n) (ha : a ≠ 0) : 0 < ρ t c z a (Complex.I • a) := by
      have hs := (hw c).contDiffAt ((isOpen_univ.prod c.openDom).mem_nhds
        (show (t,z) ∈ univ ×ˢ c.dom from ⟨mem_univ _,hz⟩))
      unfold ρ
      rw [deformed_half Ω _ c hz]
      exact StrictMixed.slice_positive c (W := W) hs (hp c (t,z) ⟨ht,hz⟩) a ha
    have hc : ContinuousAt (fun q : ℝ × Coord n => ρ q.1 c q.2) (t,z) :=
      (hr c).continuousOn.continuousAt
        ((isOpen_univ.prod c.openDom).mem_nhds ⟨mem_univ _,hz⟩)
    have he : ContinuousAt (fun q : ℝ × Y => (q.1,reader c q.2)) (t,y) :=
      continuousAt_fst.prodMk (hd.continuousAt.comp continuousAt_snd)
    have hY : ContinuousAt (fun q : ℝ × Y => q.2) (t,y) := continuousAt_snd
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [he.eventually (spatial_positive_near hc hp'),
      hY.tendsto (c.openImage.mem_nhds hy)] with q hq hq'
    obtain ⟨hm,heq,_⟩ := readSpec c hq'
    exact ⟨c,reader c q.2,hm,heq,hq⟩
  obtain ⟨S,V,ho,_,hs,hv,hg⟩ := generalized_tube_lemma isCompact_Icc isCompact_univ
    isOpen_interior hi
  refine ⟨S,ho,hs,?_⟩
  intro t ht
  have hW : SmoothPotential (n := n) (W t) := by
    apply (smoothPotential_iff_chartwise _).2
    intro c
    exact (hw c).comp (f := fun z => (t,z)) (contDiffOn_const.prodMk contDiffOn_id)
      (fun _ hx => ⟨mem_univ _,hx⟩)
  have hpos (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) :
      ∀ a : Coord n, a ≠ 0 → 0 < Ω c z a (Complex.I • a) + ddc (W t) c z a (Complex.I • a) := by
    have hpt : (t,c.param z) ∈ G :=
      interior_subset (hg (show (t,c.param z) ∈ S ×ˢ V from ⟨ht,hv (mem_univ _)⟩))
    obtain ⟨d,w,hw',he,hf⟩ := hpt
    apply positive_on_patch hΩ hW c d hz hw' he.symm
    intro a ha
    rw [← deformed_half Ω _ d hw']
    exact hf a ha
  obtain ⟨A,hA,ha⟩ := (endpoint_of_positive hΩ hW hpos).positive
  rw [← Aubin.blend_eq hΩ hA ha,Aubin.blend_one]
  exact hA

variable {U : ℝ → Y → ℝ} {V : ℕ → ℝ → Y → ℝ}

/-- Extend one smooth approximant to a path of Kähler forms on the
whole real line, preserving the germ of the potential at every point
of the closed strip. Smoothness before reparametrization is prescribed
on the full time line. Strict positivity is needed only on [0,1]. -/
theorem StripApproximation.extend_time (h : StripApproximation Ω U V)
    (hΩ : Kahler Ω)
    (hall : ∀ j (c : Patch n Y) (p : ℝ × Coord n), p.2 ∈ c.dom →
      ContDiffAt ℝ ∞ (localPath c (V j)) p) (j : ℕ) :
    ∃ (W : ℝ → Y → ℝ) (ρ : ℝ → Forms n Y),
      SmoothAlong (n := n) univ W ∧ (∀ t, Kahler (ρ t)) ∧ Aubin.Regular ρ ∧
      (∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b, ρ t c z a b = Ω c z a b + ddc (W t) c z a b) ∧
      ∀ t ∈ Icc (0:ℝ) 1, W =ᶠ[𝓝 t] V j := by
  have hs : SmoothAlong (n := n) univ (V j) :=
    fun c p hp => (hall j c p hp.2).contDiffWithinAt
  obtain ⟨S,ho,hc,hk⟩ := strip_positive_time hΩ hs (h.strict j)
  obtain ⟨τ,hτ,hm,he⟩ := cutoff_time ho hc
  let W := V j ∘ τ
  let F := fun q : ℝ × Coord n => (τ q.1,q.2)
  have hF : ContDiff ℝ ∞ F := (hτ.comp contDiff_fst).prodMk contDiff_snd
  have hw : SmoothAlong (n := n) univ W :=
    fun c => (hs c).comp hF.contDiffOn (fun _ hp => ⟨mem_univ _,hp.2⟩)
  exact ⟨W,fun t => deformed Ω (1/2) (W t),hw,fun t => hk _ (hm t),
    strip_deformed_regular hΩ hw,fun t c _ hz => deformed_half Ω (W t) c hz,
    fun t ht => (he t ht).mono fun _ ht' => congrArg (V j) ht'⟩

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
