import NonlinearBKNMorphism.Geometry.KahlerFibrations.PolarizedActionDifferential

noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {ι : Type*} {L : LineAtlas n Y ι}
  {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]
  (A : PolarizedAction L (complexFrame G))

local notation "Z" => Coord n

/-- Differential of the polarized group action with both source and
target expressed in the specified chart. -/
def polarJet (c : Patch n Y) (g : G.carrier) (x : Z) : Z →L[ℂ] Z :=
  fderiv ℂ (fun z => reader c ((A.act g).e (c.param z))) x

/-- The centered group parameter used to translate regularity at the identity. -/
private def parameter (g h : G.carrier) : G.model := (complexFrame G).read (h * g⁻¹)

private theorem parameter_self (g : G.carrier) : parameter (G := G) g g = 0 := by
  unfold parameter
  rw [mul_inv_cancel,(complexFrame G).read_one]

private theorem parameter_hol (g : G.carrier) :
    MDifferentiableAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) (parameter (G := G) g) g := by
  let c := chartAt G.model (1 : G.carrier)
  have hc : ContMDiffOn 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) ∞ c c.source := contMDiffOn_chart
  have hr : MDifferentiableAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) (complexFrame G).read (g * g⁻¹) := by
    rw [mul_inv_cancel]
    have hd : ContMDiffAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) ∞
        (fun z : G.model => z - c 1) (c 1) :=
      contMDiffAt_iff_contDiffAt.mpr (contDiffAt_id.sub contDiffAt_const)
    exact (hd.comp 1 (hc.contMDiffAt (c.open_source.mem_nhds
      (mem_chart_source G.model 1)))).mdifferentiableAt (by simp)
  have hm : MDifferentiableAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model)
      (fun h : G.carrier => h * g⁻¹) g := mdifferentiableAt_mul_right
  exact hr.comp g hm

variable [BorelSpace Y]

/-- Recenter the group at g, leaving the point coordinate unchanged.
The jet is the partial derivative in the second factor. -/
private theorem jet_model (c : Patch n Y) (g : G.carrier) (x : Z) (hx : x ∈ c.dom)
    (h : (A.act g).e (c.param x) = c.param x) :
    ∃ D : G.model × Z → Z →L[ℂ] Z, ContDiffAt ℂ ∞ D (0,x) ∧
      ∀ᶠ k in 𝓝 g, ∀ w, polarJet A c k w = D (parameter (G := G) g k,w) := by
  let C := complexFrame G
  let F := fun p : G.model × Z => reader c ((A.act (C.pt p.1)).e ((A.act g).e (c.param p.2)))
  let D := fun p : G.model × Z => fderiv ℂ (fun w => F (p.1,w)) p.2
  have hf : ContDiffAt ℂ ∞ F (0,x) :=
    A.regular (move (A.act g) c) c x hx ⟨x,hx,h.symm⟩
  refine ⟨D,?_,?_⟩
  · have hd : ∀ᶠ p in 𝓝 ((0 : G.model),x), DifferentiableAt ℂ F p :=
      ((hf.of_le (m := 1) (by simp)).eventually (by simp)).mono
        (fun _ h => h.differentiableAt_one)
    have hr : ContDiffAt ℂ ∞ (fun p => (fderiv ℂ F p).comp
        (ContinuousLinearMap.inr ℂ G.model Z)) (0,x) :=
      (hf.fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const
    apply hr.congr_of_eventuallyEq
    filter_upwards [hd] with p hp
    have hj : HasFDerivAt (fun y : Z => (p.1,y)) (ContinuousLinearMap.inr ℂ G.model Z) p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
    exact (hp.hasFDerivAt.comp (f := fun y => (p.1,y)) p.2 hj).fderiv
  · have hm : MDifferentiableAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model)
        (fun k : G.carrier => k * g⁻¹) g := mdifferentiableAt_mul_right
    have ht : Tendsto (fun k : G.carrier => k * g⁻¹) (𝓝 g) (𝓝 1) := by
      simpa only [mul_inv_cancel] using hm.continuousAt.tendsto
    filter_upwards [ht.eventually C.pt_read] with k hk
    intro w
    unfold polarJet D F parameter
    dsimp only [C] at hk ⊢
    simp only [hk,← A.mul,inv_mul_cancel_right]

theorem polarJet_continuous (c : Patch n Y) (g : G.carrier) (x : Z) (hx : x ∈ c.dom)
    (h : (A.act g).e (c.param x) = c.param x) :
    ContinuousAt (fun p : G.carrier × Z => polarJet A c p.1 p.2) (g,x) := by
  obtain ⟨D,hD,hk⟩ := jet_model A c g x hx h
  let P := fun p : G.carrier × Z => (parameter (G := G) g p.1,p.2)
  have hs : ContinuousAt P (g,x) :=
    ((parameter_hol (G := G) g).continuousAt.tendsto.comp (continuous_fst.tendsto (g,x))).prodMk_nhds
      (continuous_snd.tendsto (g,x))
  have hd : ContinuousAt D (P (g,x)) := by
    change ContinuousAt D (parameter (G := G) g g,x)
    rw [parameter_self]
    exact hD.continuousAt
  apply (hd.comp hs).congr_of_eventuallyEq
  filter_upwards [(continuous_fst.tendsto (g,x)).eventually hk] with p hp
  exact hp p.2

theorem polarJet_hol (c : Patch n Y) (f : ℂ → G.carrier)
    (hf : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,G.model) f) (x : Z) (hx : x ∈ c.dom)
    (h : ∀ t, (A.act (f t)).e (c.param x) = c.param x) :
    Differentiable ℂ (fun t => polarJet A c (f t) x) := by
  intro t
  obtain ⟨D,hD,hk⟩ := jet_model A c (f t) x hx (h t)
  have hp := mdifferentiableAt_iff_differentiableAt.mp
    ((parameter_hol (G := G) (f t)).comp t (hf t))
  have hs : DifferentiableAt ℂ (fun s => (parameter (G := G) (f t) (f s),x)) t :=
    hp.prodMk (differentiableAt_const x)
  have hd : DifferentiableAt ℂ D (parameter (G := G) (f t) (f t),x) := by
    rw [parameter_self]
    exact hD.differentiableAt (by simp)
  apply (hd.comp t hs).congr_of_eventuallyEq
  filter_upwards [(hf t).continuousAt.tendsto.eventually hk] with s hs'
  exact hs' x

omit [BorelSpace Y] in
theorem polarJet_one (c : Patch n Y) (x : Z) (hx : x ∈ c.dom) :
    polarJet A c 1 x = ContinuousLinearMap.id ℂ Z := by
  have he : (fun z => reader c ((A.act 1).e (c.param z))) =ᶠ[𝓝 x] id := by
    filter_upwards [c.openDom.mem_nhds hx] with z hz
    rw [A.one]
    exact (Classical.choose_spec (patchInverse c)).1 z hz
  exact he.fderiv_eq.trans (hasFDerivAt_id (𝕜 := ℂ) x).fderiv

/-- Uniform control on the closed set of fixed pairs in a compact
family, with the point parameter ranging in a compact subchart. -/
theorem polarJet_bound [T2Space Y] (c : Patch n Y) (s : Set Z)
    (hs : IsCompact s) (hd : s ⊆ c.dom) (B : Set G.carrier) (hB : IsCompact B) :
    ∃ C : ℝ, ∀ g ∈ B, ∀ x ∈ s, (A.act g).e (c.param x) = c.param x →
      ‖polarJet A c g x‖ ≤ C := by
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp hB
  let _ : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let S := {p : B × s | (A.act p.1.val).e (c.param p.2.val) = c.param p.2.val}
  have hg : Continuous (fun p : B × s => p.1.val) := continuous_subtype_val.comp continuous_fst
  have hx : Continuous (fun p : B × s => p.2.val) := continuous_subtype_val.comp continuous_snd
  have hy : Continuous (fun p : B × s => c.param p.2.val) :=
    continuous_iff_continuousAt.mpr fun p =>
      (c.hol _ (hd p.2.property)).continuousAt.comp (f := fun p : B × s => p.2.val)
        (hx.continuousAt (x := p))
  have hS : IsCompact S := (isClosed_eq (A.cont.comp (hg.prodMk hy)) hy).isCompact
  let J := fun p : B × s => polarJet A c p.1.val p.2.val
  have hJ : ContinuousOn J S := by
    intro p hp
    have H := polarJet_continuous A c p.1.val p.2.val (hd p.2.property) hp
    exact (H.comp (f := fun p : B × s => (p.1.val,p.2.val))
      (hg.prodMk hx).continuousAt).continuousWithinAt
  obtain ⟨C,hC⟩ := hS.bddAbove_image hJ.norm
  refine ⟨C,fun g hg x hx h => hC ?_⟩
  exact ⟨(⟨g,hg⟩,⟨x,hx⟩),h,rfl⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
