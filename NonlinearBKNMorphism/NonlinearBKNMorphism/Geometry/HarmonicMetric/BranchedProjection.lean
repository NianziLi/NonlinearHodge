import NonlinearBKNMorphism.Geometry.HarmonicMetric.BranchedCurve

/-!
# The projection of the ramified compact curve and its branch chart

The covering coordinates of the torus and the two coordinates of the
sphere provide the ambient analytic functions needed for each chart.
-/

noncomputable section
namespace NonlinearBKNMorphism.Branched

open Set Filter Examples DegreeChange
open scoped ContDiff Manifold Topology Examples.Square GraphDegree.Elliptic

local notation "J" => 𝓘(ℂ,ℂ)
set_option maxHeartbeats 1400000

theorem seed_at (x : Curve) : ∃ c : Seed x, root x = ↑(0:ℂ) →
    ∀ t, (c.path t).1 = Square.π (chartAt ℂ (b x) (b x) + t^2) := by
  let d := chartAt ℂ (b x)
  let e := chartAt ℂ (root x)
  let z := d (b x)
  let w := e (root x)
  let f (u : ℂ) := e (meromorphicFunction (Square.π u))
  have hd : b x ∈ d.source := mem_chart_source _ _
  have he : root x ∈ e.source := mem_chart_source _ _
  have hc : e = affineChart ∨ e = inftyChart := chart_mem_atlas ℂ (root x)
  have hz : Square.π z = b x := torus_right _ _ hd
  have h₀ : meromorphicFunction (Square.π z) ∈ e.source := by
    rw [hz,← equation x]
    exact (squared_value e hc _ he).1
  have hf : AnalyticAt ℂ f z ∧ (f z = 0 → deriv f z ≠ 0) :=
    exists_function.choose_spec.2.2 z e hc h₀
  have hw : w^2 = f z := coordinate_equation x x he hd
  obtain ⟨L⟩ := local_model hf.1 hw hf.2
  let u (q : Curve) := (d (b q),e (root q))
  let path (t : ℂ) := (Square.π (L.base t),e.symm (L.fiber t))
  have hc₁ : Continuous b := continuous_subtype_val.fst
  have hc₂ : Continuous root := continuous_subtype_val.snd
  have h₁ : ∀ᶠ q in 𝓝 x, b q ∈ d.source :=
    hc₁.continuousAt.eventually (d.open_source.eventually_mem hd)
  have h₂ : ∀ᶠ q in 𝓝 x, root q ∈ e.source :=
    hc₂.continuousAt.eventually (e.open_source.eventually_mem he)
  have hu (q : Curve) (hq : b q ∈ d.source) (hq' : root q ∈ e.source) :
      ContinuousAt u q :=
    ((d.continuousAt hq).comp hc₁.continuousAt).prodMk
      ((e.continuousAt hq').comp hc₂.continuousAt)
  have hq : Tendsto u (𝓝 x) (𝓝 (z,w)) := hu x hd he
  have hd' : ContMDiffOn J J ∞ d d.source := contMDiffOn_chart
  have he' : ContMDiffOn J J ∞ e e.source := contMDiffOn_chart
  have hei : ContMDiffOn J J ∞ e.symm e.target := contMDiffOn_chart_symm
  refine ⟨⟨L.coord ∘ u,path,L.center,?_,?_,?_,?_,?_⟩,?_⟩
  · unfold path
    rw [L.base_zero,L.fiber_zero,hz,e.left_inv he]
    rfl
  · filter_upwards [h₁,h₂,hq.eventually L.smooth.eventually_analyticAt] with y hy hy' ha
    refine ⟨ha.continuousAt.comp (hu y hy hy'),?_⟩
    rintro q t rfl ⟨h,h'⟩
    have hq₁ : ContMDiffAt J J ∞ (fun τ => d (b (q τ))) t :=
      (hd'.contMDiffAt (d.open_source.mem_nhds hy)).comp t h
    have hq₂ : ContMDiffAt J J ∞ (fun τ => e (root (q τ))) t :=
      (he'.contMDiffAt (e.open_source.mem_nhds hy')).comp t h'
    exact (contMDiffAt_iff_contDiffAt.mpr ha.contDiffAt).comp (f := u ∘ q) (g := L.coord) t
      (hq₁.prodMk_space hq₂)
  · filter_upwards [L.analyticBase.eventually_analyticAt,
      L.analyticFiber.eventually_analyticAt] with t ha hb
    exact ⟨(projection_smooth _).comp t (contMDiffAt_iff_contDiffAt.mpr ha.contDiffAt),
      (hei.contMDiffAt (e.open_target.mem_nhds (sphere_target e hc _))).comp t
        (contMDiffAt_iff_contDiffAt.mpr hb.contDiffAt)⟩
  · filter_upwards [h₁,h₂,hq.eventually L.left] with y hy hy' hl
    obtain ⟨a,a'⟩ := hl (coordinate_equation x y hy' hy)
    change (Square.π (L.base (L.coord (u y))),e.symm (L.fiber (L.coord (u y)))) = _
    rw [a,a']
    exact Prod.ext (torus_right _ _ hy) (e.left_inv hy')
  · have ht : Tendsto L.base (𝓝 0) (𝓝 z) := by
      simpa only [L.base_zero] using L.analyticBase.continuousAt.tendsto
    have hg : Continuous meromorphicFunction := exists_function.choose_spec.1
    have hg' : Tendsto (fun t => meromorphicFunction (Square.π (L.base t))) (𝓝 0)
        (𝓝 (meromorphicFunction (Square.π z))) :=
      hg.continuousAt.tendsto.comp (Square.covering.continuous.continuousAt.tendsto.comp ht)
    filter_upwards [L.equation,L.right,hg'.eventually (e.open_source.eventually_mem h₀),
      ht.eventually (d.open_target.eventually_mem (d.map_source hd))] with t h a k ht'
    have hm : path t ∈ points := by
      change squared (e.symm (L.fiber t)) = meromorphicFunction (Square.π (L.base t))
      rw [squared_chart e hc,h]
      exact e.left_inv k
    refine ⟨hm,?_⟩
    change L.coord (chartAt ℂ (b x) (Square.π (L.base t)),e (e.symm (L.fiber t))) = t
    rw [torus_left _ ht',e.right_inv (sphere_target e hc _),a]
  · intro hx t
    have hw' : w = 0 := by unfold w e; rw [hx]; rfl
    exact congrArg Square.π (L.branch hw' t)

theorem patch_at (x : Curve) : ∃ P : Patch points, x ∈ P.e.source ∧ P.e x = 0 ∧
    (root x = ↑(0:ℂ) → ∀ t ∈ P.e.target,
      b (P.e.symm t) = Square.π (chartAt ℂ (b x) (b x) + t^2)) := by
  obtain ⟨c,h⟩ := seed_at x
  obtain ⟨P,hx,h₀,hp⟩ := c.patch
  exact ⟨P,hx,h₀,fun he t ht => (congrArg Prod.fst (hp t ht)).trans (h he t)⟩

def cover : Cover points where
  patch x := (patch_at x).choose
  source x := (patch_at x).choose_spec.1

instance curveCharts : ChartedSpace ℂ Curve := cover.charts

instance curveComplex : IsManifold J ∞ Curve := cover.manifold

theorem b_smooth : ContMDiff J J ∞ b := cover.smooth_fst

theorem root_smooth : ContMDiff J J ∞ root := cover.smooth_snd

theorem b_local_on (s : Curve) : ∃ f : Curve → ℂ, ∀ᶠ x in 𝓝 s,
    ContMDiffAt J J ∞ f x ∧ b x = Square.π (f x) := by
  let d := chartAt ℂ (b s)
  have hd : ContMDiffOn J J ∞ d d.source := contMDiffOn_chart
  refine ⟨d ∘ b,?_⟩
  filter_upwards [(b_smooth s).continuousAt.eventually
    (d.open_source.eventually_mem (mem_chart_source ℂ (b s)))] with x hx
  exact ⟨(hd.contMDiffAt (d.open_source.mem_nhds hx)).comp x (b_smooth x),
    (torus_right (b s) _ hx).symm⟩

theorem b_local (s : Curve) : ∃ f : Curve → ℂ, ContMDiffAt J J ∞ f s ∧
    ∀ᶠ x in 𝓝 s, b x = Square.π (f x) := by
  obtain ⟨f,h⟩ := b_local_on s
  exact ⟨f,h.self_of_nhds.1,h.mono fun _ hx => hx.2⟩

theorem exists_zero : ∃ x : Curve, root x = ↑(0:ℂ) := by
  obtain ⟨s,hs⟩ := exists_function.choose_spec.2.1
  have h : (s,(↑(0:ℂ) : Sphere)) ∈ points := by
    change (↑((0:ℂ)^2) : Sphere) = meromorphicFunction s
    rw [zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact hs.symm
  exact ⟨⟨_,h⟩,rfl⟩

theorem branch_chart : ∃ (e : OpenPartialHomeomorph Curve ℂ) (b₀ : ℂ), 0 ∈ e.target ∧
    ContMDiffOn J J ∞ e e.source ∧ ContMDiffOn J J ∞ e.symm e.target ∧
    ∀ᶠ t in 𝓝 (0:ℂ), b (e.symm t) = Square.π (b₀ + t^2) := by
  obtain ⟨x,hx⟩ := exists_zero
  let e := chartAt ℂ x
  obtain ⟨h₁,h₂,h₃⟩ := (patch_at x).choose_spec
  have h : 0 ∈ e.target := h₂ ▸ e.map_source h₁
  exact ⟨e,chartAt ℂ (b x) (b x),h,contMDiffOn_chart,contMDiffOn_chart_symm,
    (e.open_target.eventually_mem h).mono (h₃ hx)⟩

end NonlinearBKNMorphism.Branched
