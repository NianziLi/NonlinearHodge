import NonlinearBKNMorphism.Analysis.HarmonicMaps.CartanFrameCoordinates
import NonlinearBKNMorphism.Analysis.HarmonicMaps.InvariantMetricCoordinates
import NonlinearBKNMorphism.Analysis.HarmonicMaps.SmoothCompleteGeodesicFlow

noncomputable section
open Filter ChartedSpace IsManifold
open scoped Manifold ContDiff Topology
open NzLean.Algebra.RealFormDifferentialExtension
open NzLean.Algebra.LocalHolomorphicIntegration
open ComplexFiberBundle.Algebra.LieGroups
open ComplexFiberBundle.Algebra.LieGroups.CentralExtension
open ComplexFiberBundle.Analysis.HarmonicMaps.CompactRealFormMetricDescent
open ComplexFiberBundle.Analysis.HarmonicMaps.CartanHorizontalCurvature

namespace ComplexFiberBundle.Analysis.HarmonicMaps.CartanGeometry
set_option maxHeartbeats 2400000

variable (X E : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [LieGroup 𝓘(ℂ,E) ∞ G]
  (S : Subgroup G) [ChartedSpace X S] [LieGroup 𝓘(ℝ,X) ∞ S]
  (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
  [ChartedSpace W (G ⧸ S)] [IsManifold 𝓘(ℝ,W) ∞ (G ⧸ S)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

variable [IsTopologicalGroup G] [FiniteDimensional ℂ E] [FiniteDimensional ℝ W]
  (hπ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ (QuotientGroup.mk : G → G ⧸ S))
  (hs : SmoothQuotientSections E S W)
  (h : (G ⧸ S) → W →L[ℝ] W →L[ℝ] ℝ)
  (hinv : ∀ (b : G) (q : G ⧸ S) (v w : W),
        h (b • q)
          (chartDifferential W W (fun p : G ⧸ S => b • p) q v)
          (chartDifferential W W (fun p : G ⧸ S => b • p) q w) = h q v w)
  (hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,E) ∞ S.subtype)
  (hJ : ∀ g : G, Function.Bijective (translatedFrame X E S W g))
  (hm : IsSmoothRiemannianMetric W h)

local notation "πS" => (QuotientGroup.mk : G → G ⧸ S)
local notation "u₀" => unitCoord E G

omit [FiniteDimensional ℂ E] [LieGroup 𝓘(ℂ,E) ∞ G] [IsTopologicalGroup G]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
lemma orbit_deriv (g : G) (v : E) (f : ℝ → G)
    (f0 : f 0 = 1) (fa : ∀ s t : ℝ, f (s+t) = f s * f t)
    (ft : Tendsto f (𝓝 0) (𝓝 1))
    (fd : HasDerivAt (fun t => chartAt E (1 : G) (f t)) v 0)
    (t : ℝ) (u : G → F) (du : DifferentiableAt ℝ (germ E u (g * f t)) u₀) :
    HasDerivAt (fun s => u (g * f s)) (along E u (g * f t) v) t := by
  let e := chartAt E (1 : G)
  let U := fun s => e (f (s-t))
  have he : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id' t).sub_const t
  have d : HasDerivAt U v t := by
    have h₁ : HasDerivAt (fun s => e (f s)) v ((fun s : ℝ => s-t) t) := by simp only [sub_self]; exact fd
    simpa only [one_smul,Function.comp_def] using h₁.scomp (h := fun s => s-t) t he
  have hp : U t = u₀ := by simp only [U,sub_self,f0]; rfl
  have H : HasFDerivAt (germ E u (g * f t))
      (fderiv ℝ (germ E u (g * f t)) u₀) (U t) := by
    rw [hp]
    exact du.hasFDerivAt
  apply (H.comp_hasDerivAt t d).congr_of_eventuallyEq
  have ht := he.continuousAt.tendsto
  rw [sub_self] at ht
  filter_upwards [(ft.comp ht) (e.open_source.mem_nhds (mem_chart_source E (1 : G)))]
    with s hs
  change u (g * f s) = u (g * f t * e.symm (e (f (s-t))))
  change f (s-t) ∈ e.source at hs
  rw [e.left_inv hs,mul_assoc,← fa,add_comm t (s-t),sub_add_cancel]

include hπ hs hi hJ hm hinv in
/-- The projection of any translated imaginary one-parameter subgroup
is the base of an integral curve of the actual geodesic spray. -/
theorem quotient_ray (g : G) (x : X) (f : ℝ → G)
    (f0 : f 0 = 1) (fa : ∀ s t : ℝ, f (s+t) = f s * f t)
    (ft : Tendsto f (𝓝 0) (𝓝 1))
    (fd : HasDerivAt (fun t => chartAt E (1 : G) (f t))
      (Complex.I • differential X E S.subtype x) 0) :
    ∃ c : ℝ → TangentBundle 𝓘(ℝ,W) (G ⧸ S),
      c 0 = ⟨πS g,quotientFrame X E S W g x⟩ ∧
      IsMIntegralCurve c (geodesicSpray h) ∧ ∀ t, (c t).1 = πS (g * f t) := by
  let C := fun a : G => (⟨πS a,quotientFrame X E S W a x⟩ :
    TangentBundle 𝓘(ℝ,W) (G ⧸ S))
  let c := fun t : ℝ => C (g * f t)
  refine ⟨c,?_,?_,fun _ => rfl⟩
  · unfold c
    rw [f0,mul_one]
  intro t
  let b := g * f t
  let a := πS b
  let e := extChartAt 𝓘(ℝ,W).tangent (c t)
  have ha : πS b ∈ (chartAt W a).source := mem_chart_source W a
  have hs₁ : ∀ᶠ s in 𝓝 t, πS (g * f s) ∈ (chartAt W a).source := by
    have hsub := ((hasDerivAt_id' t).sub_const t).continuousAt.tendsto
    simp only [sub_self] at hsub
    have H := (tendsto_const_nhds (x := b)).mul (ft.comp hsub)
    rw [mul_one] at H
    have ht : Tendsto (fun s => g * f s) (𝓝 t) (𝓝 b) := by
      apply H.congr'
      filter_upwards with s
      change g * f t * f (s-t) = g * f s
      rw [mul_assoc,← fa,add_comm t (s-t),sub_add_cancel]
    exact ((hπ b).continuousAt.tendsto.comp ht).eventually
      ((chartAt W a).open_source.mem_nhds ha)
  have he : (e ∘ c) =ᶠ[𝓝 t]
      fun s => (pos S W a (g * f s), A X E S W a x (g * f s)) := by
    filter_upwards [hs₁] with s hs'
    rw [A_eq X E S W hπ a x _ hs']
    rfl
  have hp := orbit_deriv E g _ f f0 fa ft fd t (pos S W a)
    ((pos_smooth E S W hπ a b ha).differentiableAt (by decide))
  have hv := orbit_deriv E g _ f f0 fa ft fd t (A X E S W a x)
    ((A_smooth X E S W hπ a x b ha).differentiableAt (by decide))
  have hz : HasDerivAt (e ∘ c) (show W × W from geodesicSpray h (c t)) t := by
    change HasDerivAt (e ∘ c) (sprayInChart (metricChristoffel (metricInChart h a))
      ((e ∘ c) t)) t
    rw [he.self_of_nhds]
    have hq := (hp.prodMk hv).congr_of_eventuallyEq he
    change HasDerivAt (e ∘ c)
      (A X E S W a x b,horizontal X E S (A X E S W a x) b x) t at hq
    rw [horizontal_A X E S W hπ hs h hinv hi hJ hm (metricInChart_smooth hm)
      a b ha x x] at hq
    exact hq
  have active : ∀ᶠ s in 𝓝 t, c s ∈ e.source := by
    filter_upwards [hs₁] with s hs'
    unfold e
    rw [extChartAt_source]
    exact ⟨hs',hs',Set.mem_univ _⟩
  have hc : ContinuousAt c t := by
    have hcont : ContinuousAt e.symm ((e ∘ c) t) := by
      exact (continuousAt_extChartAt_symm' (I := 𝓘(ℝ,W).tangent) active.self_of_nhds)
    apply (hcont.comp (f := e ∘ c) hz.continuousAt).congr_of_eventuallyEq
    filter_upwards [active] with s hs'
    exact (e.left_inv hs').symm
  refine ⟨hc,?_⟩
  have hr : Set.range 𝓘(ℝ, ℝ) = Set.univ :=
    Set.eq_univ_of_forall fun y => ⟨y, rfl⟩
  rw [hr,hasFDerivWithinAt_univ]
  rw [hasDerivAt_iff_hasFDerivAt] at hz
  exact hz

end ComplexFiberBundle.Analysis.HarmonicMaps.CartanGeometry
end
