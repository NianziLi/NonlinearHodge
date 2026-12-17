import ComplexFiberBundle.Geometry.Mabuchi.ChartMabuchiTrace

noncomputable section
open Set Filter Topology ChartedSpace MeasureTheory
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition515
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Analysis.HarmonicMaps
open ComplexFiberBundle.Analysis.HarmonicMaps.CompactRealFormMetricDescent
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
open ComplexFiberBundle.Geometry.Mabuchi
open Orbit Orbit.LieChart GeodesicTrace InducedOrbit IntegralTransport PotentialConnection
namespace ComplexFiberBundle.Geometry.Mabuchi.HarmonicOrbit

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace V Q]
  {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y]
  [IsManifold 𝓘(ℂ,Coord n) ∞ Y]

variable {q : Q} {j : Q → Forms n Y} {p : ℝ → Q} {v w : V}

def CoefficientSmooth (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V Q]
    (j : Q → Forms n Y) (q : Q) : Prop :=
  ∀ c z, z ∈ (c : Patch n Y).dom → ∀ a d,
    ContDiffAt ℝ ∞ (fun s => j ((chartAt V q).symm s) c z a d) (chartAt V q q)

theorem chartJet_composition {f : Q → ℝ} (h : ChartJet V q p v w)
    (hf : ContDiffAt ℝ ∞ (f ∘ (chartAt V q).symm) (chartAt V q q)) :
    let F := f ∘ (chartAt V q).symm
    let x := chartAt V q q
    HasDerivAt (f ∘ p) (fderiv ℝ F x v) 0 ∧
    deriv (deriv (f ∘ p)) 0 = fderiv ℝ (fderiv ℝ F) x v v + fderiv ℝ F x w := by
  intro F x
  let c := chartAt V q ∘ p
  have ec : c 0 = x := congrArg (chartAt V q) h.1
  have hs : ContDiffAt ℝ ∞ F (c 0) := by rw [ec]; exact hf
  have eq : f ∘ p =ᶠ[𝓝 0] F ∘ c := by
    have hp : p 0 ∈ (chartAt V q).source := by rw [h.1]; exact mem_chart_source _ _
    filter_upwards [h.2.1 ((chartAt V q).open_source.mem_nhds hp)] with t ht
    exact congrArg f ((chartAt V q).left_inv ht).symm
  obtain ⟨_,_,hc,hd,he⟩ := h
  have h₁ := (hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
    hc.1.self_of_nhds.hasDerivAt
  have h₂ := (hc.chain hs).deriv
  rw [ec,hd] at h₁
  change (chartAt V q ∘ p) 0 = x at ec
  rw [ec,hd,he] at h₂
  exact ⟨h₁.congr_of_eventuallyEq eq,eq.deriv.deriv_eq.trans h₂⟩

variable [IsManifold 𝓘(ℝ,V) ∞ Q] {m : Q → V →L[ℝ] V →L[ℝ] ℝ}

/-- Images of all geodesic two-jets have parallel velocity, using a
single linear realization of all initial velocities. -/
def GeodesicJets (m : Q → V →L[ℝ] V →L[ℝ] ℝ) (j : Q → Forms n Y) (q : Q)
    (L : V →ₗ[ℝ] (Y → ℝ)) : Prop :=
  ∀ v : V, ∃ c : ℝ → Q, ChartJet V q c v (-(connection m q v v)) ∧
    AmbientSpeed (j ∘ c) (L v) ∧ ∃ u, ParallelVelocity (j ∘ c) u

variable {L : V →ₗ[ℝ] (Y → ℝ)}

theorem chart_speed (hj : CoefficientSmooth V j q) (hg : GeodesicJets m j q L)
    (v : V) :
    SmoothPotential (n := n) (L v) ∧ (∫ y, L v y ∂volumeOf (j q)) = 0 ∧
    ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      fderiv ℝ (fun s => j ((chartAt V q).symm s) c z a b) (chartAt V q q) v =
        ddc (L v) c z a b := by
  obtain ⟨p,hp,hv,_⟩ := hg v
  have hn := hv.2.1
  rw [Function.comp_apply,hp.1] at hn
  refine ⟨hv.1,hn,?_⟩
  intro c z hz a b
  exact (chartJet_composition (f := fun s => j s c z a b) hp (hj c z hz a b)).1.unique
    (hv.2.2 c z hz a b)

theorem transfer_jet [CompactSpace Y] [T2Space Y]
    (hj : CoefficientSmooth V j q) (hg : GeodesicJets m j q L)
    (h : ChartJet V q p v w) :
    AmbientSpeed (j ∘ p) (L v) ∧
    AmbientAcceleration (j ∘ p) (L (w + connection m q v v)) := by
  let r := w + connection m q v v
  obtain ⟨h₀,h₁,h₂⟩ := chart_speed hj hg v
  obtain ⟨hs,hn,hd⟩ := chart_speed hj hg r
  obtain ⟨σ,hσ,_,u,hu⟩ := hg v
  have he : (j ∘ σ) 0 = (j ∘ p) 0 := by simp [hσ.1,h.1]
  have e : (j ∘ p) 0 = j q := congrArg j h.1
  refine ⟨⟨h₀,by rw [e];exact h₁,?_⟩,hs,by rw [e];exact hn,u 0,
    (hu.2.1 0).1,by rw [← he];exact (hu.2.1 0).2,?_,?_⟩
  · intro c z hz a b
    have ha := (chartJet_composition (f := fun s => j s c z a b) h (hj c z hz a b)).1
    exact (h₂ c z hz a b) ▸ ha
  · intro c z hz a b
    let f := fun s => j s c z a b
    have ha := (chartJet_composition (f := f) h (hj c z hz a b)).1
    have hb := (chartJet_composition (f := f) hσ (hj c z hz a b)).1
    rw [← hb.unique (hu.2.2.1 0 c z hz a b)]
    exact ha
  · intro c z hz a b
    let f := fun s => j s c z a b
    have ha := (chartJet_composition (f := f) h (hj c z hz a b)).2
    have hb := (chartJet_composition (f := f) hσ (hj c z hz a b)).2
    have hsecond := ambient_geodesic_second hu c z hz a b
    rw [he] at hsecond
    rw [← hsecond,← hd c z hz a b]
    change deriv (deriv (f ∘ p)) 0 - deriv (deriv (f ∘ σ)) 0 =
      fderiv ℝ (f ∘ (chartAt V q).symm) (chartAt V q q) (w + connection m q v v)
    rw [ha,hb,add_sub_add_left_eq_sub,map_neg,sub_neg_eq_add,map_add]

/-- A direct comparison with the sheet equation in Definition 5.15.
No choice of a volume form or a special frame on the base is needed. -/
theorem transfer_sheets [CompactSpace Y] [T2Space Y] [FiniteDimensional ℝ V]
    {S : ComplexManifold.{0}} {D : Type} [TopologicalSpace D] {π : D → S.carrier}
    {ωS : S.carrier → S.model →L[ℝ] S.model →L[ℝ] ℝ} {h : D → Q}
    (hm : IsSmoothRiemannianMetric V m)
    (hj : ∀ q, CoefficientSmooth V j q)
    (hg : ∀ q, ∃ L, GeodesicJets m j q L)
    (hh : harmonicInSheets S π ωS m h) :
    MabuchiInSheets S π ωS (j ∘ h) := by
  intro d x χ b g
  obtain ⟨σ,hσ,hd,ht⟩ := hh.2 d
  let f := h ∘ σ
  have hf : ContinuousAt f b := hh.1.continuousAt.comp hd.self_of_nhds.1
  rw [show h d = f b by unfold f;rw [Function.comp_apply,hσ]] at ht
  obtain ⟨L,hL⟩ := hg (f b)
  refine ⟨σ,hσ,hd,transfer_trace hm j hf ?_ ht L (fun _ _ _ => transfer_jet (hj _) hL)⟩
  intro c z hz a e
  apply ((hj (f b) c z hz a e).comp b ht.1).congr_of_eventuallyEq
  filter_upwards [hf ((chartAt V (f b)).open_source.mem_nhds (mem_chart_source V (f b)))]
    with t ht
  exact congrArg (fun q => j q c z a e) ((chartAt V (f b)).left_inv ht).symm

end ComplexFiberBundle.Geometry.Mabuchi.HarmonicOrbit
end
