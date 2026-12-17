import ComplexFiberBundle.Geometry.HodgeVariation.ProjectiveDiskTrial

noncomputable section
open Filter Topology Set ChartedSpace IsManifold
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open scoped Manifold ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.Projective
open SurfaceMarking DeRhamCharts DeRhamCharts.SliceCoordinates
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

section Change
variable {M E F G : Type*} [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

private theorem transport_diff (e : OpenPartialHomeomorph M E)
    (g : OpenPartialHomeomorph M F) (L : E ≃L[ℂ] G) (K : F ≃L[ℂ] G)
    (h : ∀ z ∈ e.target, e.symm z ∈ g.source → DifferentiableAt ℂ (g ∘ e.symm) z)
    (z : G) (hz : z ∈ (e.transHomeomorph L.toHomeomorph).target)
    (hw : (e.transHomeomorph L.toHomeomorph).symm z ∈
      (g.transHomeomorph K.toHomeomorph).source) :
    DifferentiableAt ℂ ((g.transHomeomorph K.toHomeomorph) ∘
      (e.transHomeomorph L.toHomeomorph).symm) z :=
  (K.differentiable _).comp z ((h (L.symm z) hz hw).comp z (L.symm.differentiable z))

variable [ChartedSpace G M]

private theorem manifold_pair [NormedSpace ℝ G] [IsScalarTower ℝ ℂ G]
    [FiniteDimensional ℂ G] [CompleteSpace G]
    (h : ∀ e ∈ _root_.atlas G M, ∀ g ∈ _root_.atlas G M, ∀ z ∈ e.target, e.symm z ∈ g.source →
      DifferentiableAt ℂ (g ∘ e.symm) z) :
    IsManifold 𝓘(ℂ,G) 1 M ∧ IsManifold 𝓘(ℝ,G) ∞ M := by
  have hh : ∀ e ∈ _root_.atlas G M, ∀ g ∈ _root_.atlas G M,
      AnalyticOnNhd ℂ (g ∘ e.symm) (e.target ∩ e.symm ⁻¹' g.source) := by
    intro e he g hg
    exact differentiableOn_analyticOnNhd (e.symm.isOpen_inter_preimage g.open_source)
      fun z hz => (h e he g hg z hz.1 hz.2).differentiableWithinAt
  constructor
  · refine isManifold_of_contDiffOn _ _ _ ?_
    intro e g he hg z hz
    exact ((hh e he g hg z hz.1).contDiffAt (n := 1)).contDiffWithinAt
  · refine isManifold_of_contDiffOn _ _ _ ?_
    intro e g he hg z hz
    exact ((hh e he g hg z hz.1).contDiffAt (n := ∞)).restrict_scalars ℝ |>.contDiffWithinAt

variable [IsManifold 𝓘(ℂ,G) 1 M]

private theorem transported_chart (e : OpenPartialHomeomorph M E) (L : E ≃L[ℂ] G)
    (h : e.transHomeomorph L.toHomeomorph ∈ _root_.atlas G M) {x : M} (hx : x ∈ e.source) :
    ContMDiffAt 𝓘(ℂ,G) 𝓘(ℂ,E) 1 e x := by
  have he : ContMDiffAt 𝓘(ℂ,G) 𝓘(ℂ,G) 1 (e.transHomeomorph L.toHomeomorph) x :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas h) hx
  have hi : L.symm ∘ e.transHomeomorph L.toHomeomorph = ⇑e :=
    funext fun y => L.symm_apply_apply (e y)
  rw [← hi]
  exact (contMDiffAt_iff_contDiffAt.mpr L.symm.contDiff.contDiffAt).comp x he

private theorem transported_inverse (e : OpenPartialHomeomorph M E) (L : E ≃L[ℂ] G)
    (h : e.transHomeomorph L.toHomeomorph ∈ _root_.atlas G M) {z : E} (hz : z ∈ e.target) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,G) 1 e.symm z := by
  have ht : L z ∈ (e.transHomeomorph L.toHomeomorph).target := by
    change L.symm (L z) ∈ e.target
    rw [L.symm_apply_apply]; exact hz
  have he : ContMDiffAt 𝓘(ℂ,G) 𝓘(ℂ,G) 1 (e.transHomeomorph L.toHomeomorph).symm (L z) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas h) ht
  have hi : (e.transHomeomorph L.toHomeomorph).symm ∘ L = ⇑e.symm :=
    funext fun y => congrArg e.symm (L.symm_apply_apply y)
  rw [← hi]
  exact he.comp z (contMDiffAt_iff_contDiffAt.mpr L.contDiff.contDiffAt)

end Change

variable {Y S : Type*} [TopologicalSpace Y] [TopologicalSpace S] {f : Y → S}
  (A : SmoothProjectiveCurves f) {d : ℕ} (hd : ∀ t, A.baseDimension t = d)

def baseLinear {n d : ℕ} (e : n = d) : Base n ≃L[ℂ] Base d := by
  subst d
  exact ContinuousLinearEquiv.refl ℂ (Base n)

def totalLinear {n d : ℕ} (e : n = d) : (Base n × ℂ) ≃L[ℂ] (Base d × ℂ) :=
  (baseLinear e).prodCongr (ContinuousLinearEquiv.refl ℂ ℂ)

def baseChart (s : S) : OpenPartialHomeomorph S (Base d) :=
  (A.localChart s).e.transHomeomorph (baseLinear (hd s)).toHomeomorph

def fullChart (s : S) (i : ↥(A.localChart s).charts) :
    OpenPartialHomeomorph Y (Base d × ℂ) :=
  (total (A.localChart s) i.val A.continuous).transHomeomorph (totalLinear (hd s)).toHomeomorph

/-- Base atlas on each fixed-dimensional stratum of a projective family. -/
abbrev baseCharts : ChartedSpace (Base d) S where
  atlas := range (baseChart A hd)
  chartAt := baseChart A hd
  mem_chart_source s := (A.localChart s).mem
  chart_mem_atlas s := ⟨s,rfl⟩

/-- All affine slices of all projective presentations are admitted as
charts. The preferred chart at a point uses its own fiber's presentation. -/
abbrev totalCharts : ChartedSpace (Base d × ℂ) Y where
  atlas := {e | ∃ s i, fullChart A hd s i = e}
  chartAt y := fullChart A hd (f y) (sliceAt A y)
  mem_chart_source y := (active_iff (A.localChart (f y)) (sliceAt A y).val y).mpr
    ((curveCoordinates A).atPoint y).property.2
  chart_mem_atlas y := ⟨f y,sliceAt A y,rfl⟩

private theorem base_pair :
    let _ := baseCharts A hd
    IsManifold 𝓘(ℂ,Base d) 1 S ∧ IsManifold 𝓘(ℝ,Base d) ∞ S := by
  let _ := baseCharts A hd
  refine manifold_pair ?_
  rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩
  exact transport_diff (A.localChart s).e (A.localChart t).e
    (baseLinear (hd s)) (baseLinear (hd t)) (fun _ => Common.base_change A s t)

private theorem total_pair :
    let _ := totalCharts A hd
    IsManifold 𝓘(ℂ,Base d × ℂ) 1 Y ∧ IsManifold 𝓘(ℝ,Base d × ℂ) ∞ Y := by
  let _ := totalCharts A hd
  refine manifold_pair ?_
  rintro _ ⟨s,i,rfl⟩ _ ⟨t,j,rfl⟩
  refine transport_diff (total (A.localChart s) i.val A.continuous)
    (total (A.localChart t) j.val A.continuous) (totalLinear (hd s)) (totalLinear (hd t)) ?_
  intro w hw hy
  exact (transition_near (A.localChart s) i.val A.continuous (A.localChart t) j.val
    (A.compatible s t) i.property j.property hw hy).self_of_nhds

theorem baseManifold :
    let _ := baseCharts A hd
    IsManifold 𝓘(ℂ,Base d) 1 S := (base_pair A hd).1

theorem baseRealManifold :
    let _ := baseCharts A hd
    IsManifold 𝓘(ℝ,Base d) ∞ S := (base_pair A hd).2

theorem totalManifold :
    let _ := totalCharts A hd
    IsManifold 𝓘(ℂ,Base d × ℂ) 1 Y := (total_pair A hd).1

theorem totalRealManifold :
    let _ := totalCharts A hd
    IsManifold 𝓘(ℝ,Base d × ℂ) ∞ Y := (total_pair A hd).2

theorem base_contMDiffAt (s : S) {x : S} (hx : x ∈ (A.localChart s).e.source) :
    let _ := baseCharts A hd
    ContMDiffAt 𝓘(ℂ,Base d) 𝓘(ℂ,Base (A.baseDimension s)) 1 (A.localChart s).e x := by
  let _ := baseCharts A hd
  let _ := baseManifold A hd
  exact transported_chart (A.localChart s).e (baseLinear (hd s)) (by exact ⟨s,rfl⟩) hx

theorem base_symm_contMDiffAt (s : S) {z : Base (A.baseDimension s)}
    (hz : z ∈ (A.localChart s).e.target) :
    let _ := baseCharts A hd
    ContMDiffAt 𝓘(ℂ,Base (A.baseDimension s)) 𝓘(ℂ,Base d) 1 (A.localChart s).e.symm z := by
  let _ := baseCharts A hd
  let _ := baseManifold A hd
  exact transported_inverse (A.localChart s).e (baseLinear (hd s)) (by exact ⟨s,rfl⟩) hz

theorem total_contMDiffAt (s : S) (i : ↥(A.localChart s).charts)
    {y : Y} (hy : y ∈ active (A.localChart s) i.val) :
    let _ := totalCharts A hd
    ContMDiffAt 𝓘(ℂ,Base d × ℂ) 𝓘(ℂ,Base (A.baseDimension s) × ℂ) 1
      (total (A.localChart s) i.val A.continuous) y := by
  let _ := totalCharts A hd
  let _ := totalManifold A hd
  exact transported_chart (total (A.localChart s) i.val A.continuous)
    (totalLinear (hd s)) (by exact ⟨s,i,rfl⟩) hy

theorem total_symm_contMDiffAt (s : S) (i : ↥(A.localChart s).charts)
    {z : Base (A.baseDimension s) × ℂ} (hz : z ∈ domain (A.localChart s) i.val) :
    let _ := totalCharts A hd
    ContMDiffAt 𝓘(ℂ,Base (A.baseDimension s) × ℂ) 𝓘(ℂ,Base d × ℂ) 1
      (total (A.localChart s) i.val A.continuous).symm z := by
  let _ := totalCharts A hd
  let _ := totalManifold A hd
  exact transported_inverse (total (A.localChart s) i.val A.continuous)
    (totalLinear (hd s)) (by exact ⟨s,i,rfl⟩) hz

variable (hn : ∀ t, Nonempty (CurveFiber f t)) (s : S)

/-- In the given total chart, the inclusion inserts the fixed base point
and undoes the additive recentering in the scalar coordinate. -/
theorem fiber_inclusion :
    let _ := totalCharts A hd
    let _ := charts A hn s
    ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,Base d × ℂ) 1 (Subtype.val : CurveFiber f s → Y) := by
  intro hY hX x
  refine contMDiffAt_iff.mpr ⟨continuous_subtype_val.continuousAt,?_⟩
  let R := A.localChart (f x.val)
  let a := (sliceAt A x.val).val
  let c := Common.center (curveCoordinates A) x.val
  let L := totalLinear (hd (f x.val))
  let e := chartAt ℂ x
  have hh : ContDiff ℂ 1 (fun z : ℂ => L (R.e s, z + c)) :=
    L.contDiff.comp (contDiff_const.prodMk (contDiff_id.add contDiff_const))
  apply ContDiffAt.contDiffWithinAt
  apply hh.contDiffAt.congr_of_eventuallyEq
  filter_upwards [e.open_target.mem_nhds (e.map_source (mem_chart_source ℂ x))] with z hz
  change (s,z) ∈ Common.region R a c at hz
  change L (R.coordinates a (Common.inverse R a c hn s z).val) = L (Common.input R c (s,z))
  rw [Common.inverse_val R a c hn hz, (point_spec R a hz.2).2]

/-- The fiber chart is the restriction of the second total-space
coordinate translated by the same scalar as in the fiber atlas. -/
theorem fiber_restrict (x : CurveFiber f s) :
    let _ := totalCharts A hd
    let _ := charts A hn s
    ∃ h : Y → ℂ, ContMDiffAt 𝓘(ℂ,Base d × ℂ) 𝓘(ℂ,ℂ) 1 h x.val ∧
      ∀ᶠ z in 𝓝 x, h z.val = chartAt ℂ x z := by
  intro hY hX
  let R := A.localChart (f x.val)
  let a := sliceAt A x.val
  let c := Common.center (curveCoordinates A) x.val
  let F := fun w : Base (A.baseDimension (f x.val)) × ℂ => w.2 - c
  have hh : ContDiff ℂ 1 F := contDiff_snd.sub contDiff_const
  refine ⟨F ∘ total R a.val A.continuous,?_,Eventually.of_forall fun z => rfl⟩
  exact (contMDiffAt_iff_contDiffAt.mpr hh.contDiffAt).comp _ (total_contMDiffAt A hd (f x.val)
    a ((active_iff R a.val x.val).mpr ((curveCoordinates A).atPoint x.val).property.2))

/-- In adapted affine charts the family projection is the linear projection
to the first factor. -/
theorem projection :
    let _ := baseCharts A hd
    let _ := totalCharts A hd
    ContMDiff 𝓘(ℂ,Base d × ℂ) 𝓘(ℂ,Base d) 1 f := by
  intro hS hY y
  refine contMDiffAt_iff.mpr ⟨A.continuous.continuousAt,?_⟩
  let e := chartAt (Base d × ℂ) y
  have hh : ContDiff ℂ 1 (Prod.fst : Base d × ℂ → Base d) := contDiff_fst
  apply ContDiffAt.contDiffWithinAt
  apply hh.contDiffAt.congr_of_eventuallyEq
  filter_upwards [e.open_target.mem_nhds (e.map_source (mem_chart_source _ y))] with z hz
  exact congrArg Prod.fst (e.right_inv hz)

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.Projective
end
