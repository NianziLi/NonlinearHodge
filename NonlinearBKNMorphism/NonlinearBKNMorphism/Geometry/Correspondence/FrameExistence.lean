import NonlinearBKNMorphism.Geometry.Correspondence.ProjectiveMonodromy
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Projective frames on a spanning connected image

The homogeneous representatives need not be continuous. Analytic
continuation is performed on normalized lifts. A basis of points on
the image then has a simultaneous nonzero coordinate locus, and any
point there prescribes the required rescaling of the basis.
-/

noncomputable section

open NonlinearHodge.PaperGeometry
open ComplexFiberBundle.Geometry.FlatBundles
open ComplexFiberBundle.Geometry.FlatBundles.LinearSlice.Chow
open LinearSlice AffineCoordinates Equivariance JointAuxiliary
open Filter Set Metric
open scoped Manifold ContDiff Topology


namespace NonlinearBKNMorphism.ProjectiveMonodromy.Coordinates

universe u

variable {Y : ComplexManifold.{u}} {I : Type} [Fintype I] (c : Coordinates Y I)

theorem open_nonzero (L : V I →L[ℂ] ℂ) : IsOpen {x | L (c.lift x) ≠ 0} := by
  let _ := standard Y
  have h : ProjectiveEmbedding (dim Y) c.lift := c.embedding
  exact isOpen_iff_mem_nhds.mpr fun _ hx => h.nonzero_near hx

/-- The locus where a homogeneous linear equation holds locally is
closed. The affine normalization may be chosen separately at each point. -/
theorem closed_local_zero (L : V I →L[ℂ] ℂ) :
    IsClosed {x | ∀ᶠ y in 𝓝 x, L (c.lift y) = 0} := by
  apply isClosed_of_closure_subset
  intro x hx
  let U := innerSL ℂ (c.lift x)
  have hu : U (c.lift x) ≠ 0 := inner_self_ne_zero.mpr (c.nonzero x)
  let e := chartAt Y.model x
  let F := L ∘ normalizedChartLift Y.model c.lift U x
  have ha : AnalyticAt ℂ F (e x) := (L.analyticAt _).comp (c.analytic x U hu)
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp ha.eventually_analyticAt
  have he : x ∈ e.source := mem_chart_source _ _
  have ht : ∀ᶠ y in 𝓝 x, y ∈ e.source ∧ e y ∈ ball (e x) r :=
    (e.open_source.eventually_mem he).and
      ((e.continuousAt he).eventually (ball_mem_nhds _ hr))
  obtain ⟨z,⟨hz,hz'⟩,hZ⟩ := mem_closure_iff_nhds.mp hx _ ht
  have ht' : Tendsto e.symm (𝓝 (e z)) (𝓝 z) := by
    simpa only [e.left_inv hz] using (e.symm.continuousAt (e.map_source hz)).tendsto
  have h₀ : F =ᶠ[𝓝 (e z)] 0 := by
    filter_upwards [ht'.eventually (show ∀ᶠ y in 𝓝 z, L (c.lift y) = 0 from hZ)] with t ht
    change L ((U (c.lift (e.symm t)))⁻¹ • c.lift (e.symm t)) = 0
    rw [map_smul,ht,smul_zero]
  have h₁ : AnalyticOnNhd ℂ F (ball (e x) r) := fun _ h => hb h
  have h₂ := h₁.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (e x) r).isPreconnected hz' h₀
  show ∀ᶠ y in 𝓝 x, L (c.lift y) = 0
  filter_upwards [ht,(c.open_nonzero U).eventually_mem hu] with y hy hy'
  have h := h₂ hy.2
  change L ((U (c.lift (e.symm (e y))))⁻¹ • c.lift (e.symm (e y))) = 0 at h
  rw [e.left_inv hy.1,map_smul,smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hy')

variable [ConnectedSpace Y.carrier]

theorem dense_nonzero (L : V I →L[ℂ] ℂ) (h : ∃ y, L (c.lift y) ≠ 0) :
    Dense {x | L (c.lift x) ≠ 0} := by
  let Z := {x | ∀ᶠ y in 𝓝 x, L (c.lift y) = 0}
  have ho : IsOpen Z := isOpen_iff_mem_nhds.mpr fun _ hx => eventually_eventually_nhds.mpr hx
  have hZ : IsClopen Z := ⟨c.closed_local_zero L,ho⟩
  apply dense_iff_inter_open.mpr
  rintro W hw ⟨w,hw'⟩
  by_contra h'
  have hwZ : w ∈ Z := by
    show ∀ᶠ z in 𝓝 w, L (c.lift z) = 0
    filter_upwards [hw.eventually_mem hw'] with z hz
    exact not_not.mp fun hn => h' ⟨z,hz,hn⟩
  obtain ⟨y,hy⟩ := h
  have hyZ : y ∈ Z := (hZ.eq_univ ⟨w,hwZ⟩).symm ▸ mem_univ y
  exact hy (show ∀ᶠ z in 𝓝 y, L (c.lift z) = 0 from hyZ).self_of_nhds

omit [ConnectedSpace Y.carrier] in
private theorem basis_in_range (hs : Submodule.span ℂ (Set.range (fun y => (c.lift y).ofLp)) = ⊤) :
    ∃ b : Module.Basis I ℂ (I → ℂ), ∀ i, ∃ y, b i = (c.lift y).ofLp := by
  classical
  obtain ⟨κ,a,_,hsp,hli⟩ := exists_linearIndependent' ℂ (fun y => (c.lift y).ofLp)
  let b := Module.Basis.mk hli (hsp.trans hs).ge
  let e := b.indexEquiv (Pi.basisFun ℂ I)
  exact ⟨b.reindex e,fun i => ⟨a (e.symm i), by
    rw [Module.Basis.reindex_apply]
    exact Module.Basis.mk_apply hli (hsp.trans hs).ge _⟩⟩

theorem exists_all_coords (hs : Submodule.span ℂ (Set.range (fun y => (c.lift y).ofLp)) = ⊤)
    (b : Module.Basis I ℂ (I → ℂ)) :
    ∃ y, ∀ i, b.repr (c.lift y).ofLp i ≠ 0 := by
  classical
  let p := PiLp.continuousLinearEquiv 2 ℂ (fun _ : I => ℂ)
  let L := fun i => (b.coord i).toContinuousLinearMap.comp p.toContinuousLinearMap
  have hn (i : I) : ∃ y, L i (c.lift y) ≠ 0 := by
    by_contra! h
    have he : b.coord i = 0 := by
      apply LinearMap.ext_on hs
      rintro _ ⟨y,rfl⟩
      exact h y
    have he' : b.coord i (b i) = 0 := DFunLike.congr_fun he _
    simp [Module.Basis.coord_apply] at he'
  have hd (s : Finset I) : Dense {x | ∀ i ∈ s, L i (c.lift x) ≠ 0} := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s _ ih =>
      have h := (c.dense_nonzero (L i) (hn i)).inter_of_isOpen_left ih (c.open_nonzero (L i))
      simpa only [Finset.forall_mem_insert, Set.ofPred_and] using h
  obtain ⟨y,hy⟩ := (hd Finset.univ).nonempty
  exact ⟨y,fun i => hy i (Finset.mem_univ _)⟩

theorem exists_frame (hs : Submodule.span ℂ (Set.range (fun y => (c.lift y).ofLp)) = ⊤) :
    ∃ b : Module.Basis I ℂ (I → ℂ), ∀ v ∈ insert (∑ i, b i) (Set.range b),
      ∃ y : Y.carrier, ∃ k : ℂ, k ≠ 0 ∧ v = k • (c.lift y).ofLp := by
  obtain ⟨b,hb⟩ := c.basis_in_range hs
  obtain ⟨y,hy⟩ := c.exists_all_coords hs b
  let w : I → ℂˣ := fun i => Units.mk0 _ (hy i)
  refine ⟨b.unitsSMul w,?_⟩
  rintro v (rfl | ⟨i,rfl⟩)
  · refine ⟨y,1,one_ne_zero,?_⟩
    rw [one_smul]
    simp only [Module.Basis.unitsSMul_apply,Units.smul_def]
    exact b.sum_repr _
  · obtain ⟨z,hz⟩ := hb i
    exact ⟨z, w i, Units.ne_zero _, by rw [Module.Basis.unitsSMul_apply,Units.smul_def,hz]⟩

end NonlinearBKNMorphism.ProjectiveMonodromy.Coordinates

