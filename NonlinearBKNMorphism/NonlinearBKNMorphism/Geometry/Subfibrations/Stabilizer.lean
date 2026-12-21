module

public import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Geometry.Manifold.Immersion

/-!
# Stabilizer criterion via integral curves

The analytic part of Li–Sheng `lem:g_prime_tangent_princ`. We take the
one-parameter action on the ambient manifold as a global integral flow.
Closedness of the submanifold is used in passing from local to global
invariance. The smooth local retractions are the adapted-chart description
of the submanifold, with no flow-dependent hypotheses.
-/

@[expose] public section

open Set Filter Topology Bundle
open scoped Manifold ContDiff

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations

variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] {Y X : Type*}
  [TopologicalSpace Y] [ChartedSpace A Y] [TopologicalSpace X] [ChartedSpace B X]
  [IsManifold 𝓘(ℝ,A) 1 Y] [IsManifold 𝓘(ℝ,B) 1 X]

/-- The local retraction obtained by setting the normal coordinates equal to zero. -/
def LocalRetractions (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {Y X : Type*}
    [TopologicalSpace Y] [ChartedSpace A Y] [TopologicalSpace X] [ChartedSpace B X]
    (i : Y → X) : Prop :=
  ∀ y : Y, ∃ r : X → Y,
    (∀ᶠ z in 𝓝 y, r (i z) = z ∧ ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,A) 2 r (i z)) ∧
    ∀ᶠ x in 𝓝 (i y), x ∈ range i → i (r x) = x

variable {i : Y → X}
    {V : (x : X) → TangentSpace 𝓘(ℝ,B) x}
    {W : (y : Y) → TangentSpace 𝓘(ℝ,A) y}

omit [IsManifold 𝓘(ℝ,A) 1 Y] [IsManifold 𝓘(ℝ,B) 1 X] in
private theorem related_curve (hi : MDifferentiable 𝓘(ℝ,A) 𝓘(ℝ,B) i)
    (he : ∀ y, mfderiv 𝓘(ℝ,A) 𝓘(ℝ,B) i y (W y) = V (i y))
    {c : ℝ → Y} {t : ℝ} (hc : IsMIntegralCurveAt c W t) :
    IsMIntegralCurveAt (i ∘ c) V t := by
  filter_upwards [hc] with s hs
  apply (((hi (c s)).hasMFDerivAt).comp s hs).congr_mfderiv
  apply ContinuousLinearMap.ext
  intro a
  let b : ℝ := a
  change mfderiv 𝓘(ℝ,A) 𝓘(ℝ,B) i (c s) (b • W (c s)) = b • V (i (c s))
  rw [map_smul, he]

omit [IsManifold 𝓘(ℝ,A) 1 Y] [IsManifold 𝓘(ℝ,B) 1 X] in
private theorem tangent_id {f : Y → Y} {y : Y} (h : f =ᶠ[𝓝 y] id)
    (w : TangentSpace 𝓘(ℝ,A) y) :
    tangentMap 𝓘(ℝ,A) 𝓘(ℝ,A) f ⟨y,w⟩ = ⟨y,w⟩ := by
  have he := h.eq_of_nhds
  apply TotalSpace.ext he
  dsimp only [tangentMap]
  rw [h.mfderiv_eq, mfderiv_id]
  rfl

/-- Smoothness of the restricted vector field follows by differentiating
a local retraction. The field on the submanifold only has to be given
pointwise. -/
theorem smooth_restriction (hi : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,B) 1 i)
    (hr : LocalRetractions A B i)
    (hv : CMDiff 1 (fun x => (⟨x,V x⟩ : TangentBundle 𝓘(ℝ,B) X)))
    (he : ∀ y, mfderiv 𝓘(ℝ,A) 𝓘(ℝ,B) i y (W y) = V (i y)) :
    CMDiff 1 (fun y => (⟨y,W y⟩ : TangentBundle 𝓘(ℝ,A) Y)) := by
  intro y
  obtain ⟨r,hr',-⟩ := hr y
  let vx := fun x => (⟨x,V x⟩ : TangentBundle 𝓘(ℝ,B) X)
  have htr := hr'.self_of_nhds.2.contMDiffAt_tangentMap (X := vx (i y)) (m := 1)
    (by norm_num)
  apply (htr.comp y ((hv (i y)).comp y (hi y))).congr_of_eventuallyEq
  filter_upwards [eventually_eventually_nhds.mpr hr'] with z hz
  have h : r ∘ i =ᶠ[𝓝 z] id := hz.mono fun _ h => h.1
  have hc := tangentMap_comp_at (⟨z,W z⟩ : TangentBundle 𝓘(ℝ,A) Y)
    (hz.self_of_nhds.2.mdifferentiableAt (by norm_num)) ((hi z).mdifferentiableAt one_ne_zero)
  rw [tangent_id h] at hc
  exact hc.trans (congrArg (tangentMap 𝓘(ℝ,B) 𝓘(ℝ,A) r)
    (congrArg (TotalSpace.mk (i z)) (he z)))

/-- If the ambient vector field is tangent to a closed submanifold,
a complete integral curve starting on the submanifold never leaves it. -/
theorem curve_in_submanifold [CompleteSpace A]
    (hi : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,B) 1 i) (hr : LocalRetractions A B i)
    (hclosed : IsClosed (range i))
    (hv : CMDiff 1 (fun x => (⟨x,V x⟩ : TangentBundle 𝓘(ℝ,B) X)))
    (hT : ∀ y, ∃ w, mfderiv 𝓘(ℝ,A) 𝓘(ℝ,B) i y w = V (i y))
    {γ : ℝ → X} (hγ : IsMIntegralCurve γ V) (h0 : γ 0 ∈ range i) :
    ∀ t, γ t ∈ range i := by
  choose W he using hT
  have hw := smooth_restriction hi hr hv he
  have ho : IsOpen (γ ⁻¹' range i) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro t ⟨y,hy⟩
    obtain ⟨c,hc,hc'⟩ := exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless t (hw y)
    have hci := related_curve (hi.mdifferentiable one_ne_zero) he hc'
    have h := isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless
      (hv (γ t)) (hγ.isMIntegralCurveAt t) hci (by rw [Function.comp_apply,hc,hy])
    exact Filter.mem_of_superset h fun s hs => ⟨c s,hs.symm⟩
  have hc : IsClopen (γ ⁻¹' range i) := ⟨hclosed.preimage hγ.continuous, ho⟩
  exact fun t => show t ∈ γ ⁻¹' range i by rw [hc.eq_univ ⟨0,h0⟩]; exact mem_univ t

omit [IsManifold 𝓘(ℝ,A) 1 Y] [IsManifold 𝓘(ℝ,B) 1 X] in
private theorem tangent_congr {g h : ℝ → X} {t : ℝ}
    (he : g =ᶠ[𝓝 t] h) (w : TangentSpace 𝓘(ℝ,ℝ) t) :
    tangentMap 𝓘(ℝ,ℝ) 𝓘(ℝ,B) g ⟨t,w⟩ = tangentMap 𝓘(ℝ,ℝ) 𝓘(ℝ,B) h ⟨t,w⟩ := by
  apply TotalSpace.ext he.eq_of_nhds
  dsimp only [tangentMap]
  rw [he.mfderiv_eq]
  rfl

omit [IsManifold 𝓘(ℝ,A) 1 Y] [IsManifold 𝓘(ℝ,B) 1 X] in
private theorem velocity_in_range {y : Y}
    {z : TangentBundle 𝓘(ℝ,A) Y} (hz : z.1 = y)
    (h : tangentMap 𝓘(ℝ,A) 𝓘(ℝ,B) i z = ⟨i y, V (i y)⟩) :
    ∃ w, mfderiv 𝓘(ℝ,A) 𝓘(ℝ,B) i y w = V (i y) := by
  subst y
  exact ⟨z.2, (TotalSpace.mk_inj.mp h)⟩

omit [IsManifold 𝓘(ℝ,A) 1 Y] [IsManifold 𝓘(ℝ,B) 1 X] in
/-- Differentiate a curve in the submanifold by lifting with a retraction. -/
theorem tangent_of_invariant_curve (hi : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,B) 1 i)
    (hr : LocalRetractions A B i) {γ : ℝ → X}
    (hγ : IsMIntegralCurve γ V) {y : Y} (h0 : γ 0 = i y)
    (hs : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ range i) :
    ∃ w, mfderiv 𝓘(ℝ,A) 𝓘(ℝ,B) i y w = V (i y) := by
  obtain ⟨r,hr',he⟩ := hr y
  have hd : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,A) 2 r (γ 0) := by
    rw [h0]
    exact hr'.self_of_nhds.2
  have hv : Tendsto γ (𝓝 0) (𝓝 (i y)) := by
    rw [← h0]
    exact hγ.continuous.continuousAt
  have heq : i ∘ r ∘ γ =ᶠ[𝓝 0] γ := by
    filter_upwards [hv.eventually he, hs] with s h h'
    exact h h'
  let e : TangentSpace 𝓘(ℝ,ℝ) (0 : ℝ) := (1 : ℝ)
  have hg := (hd.mdifferentiableAt (by norm_num)).comp 0 (hγ 0).mdifferentiableAt
  have h := tangent_congr (B := B) heq e
  rw [tangentMap_comp_at _ ((hi _).mdifferentiableAt one_ne_zero) hg] at h
  apply velocity_in_range (z := tangentMap 𝓘(ℝ,ℝ) 𝓘(ℝ,A) (r ∘ γ) ⟨0,e⟩)
  · change r (γ 0) = y
    rw [h0]
    exact hr'.self_of_nhds.1
  · rw [h]
    change TotalSpace.mk (γ 0) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,B) γ 0 e) = _
    rw [(hγ 0).mfderiv]
    change TotalSpace.mk (γ 0) ((1 : ℝ) • V (γ 0)) = _
    rw [one_smul, h0]

/-- A complete one-parameter flow preserves the closed submanifold if
and only if its generator is tangent everywhere along the submanifold. -/
theorem stabilizer_iff_tangent [CompleteSpace A]
    (hi : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,B) 1 i) (hr : LocalRetractions A B i)
    (hclosed : IsClosed (range i))
    (hv : CMDiff 1 (fun x => (⟨x,V x⟩ : TangentBundle 𝓘(ℝ,B) X)))
    (φ : ℝ → X → X) (h0 : ∀ z, φ 0 z = z)
    (hinv : ∀ t z, φ t (φ (-t) z) = z)
    (hflow : ∀ z, IsMIntegralCurve (fun t => φ t z) V) :
    (∀ t, φ t '' range i = range i) ↔
      ∀ y, ∃ w, mfderiv 𝓘(ℝ,A) 𝓘(ℝ,B) i y w = V (i y) := by
  constructor
  · intro h y
    apply tangent_of_invariant_curve hi hr (hflow (i y)) (h0 _)
    exact Eventually.of_forall fun t => (h t).subset ⟨i y,mem_range_self y,rfl⟩
  · intro h
    have hs (t : ℝ) : MapsTo (φ t) (range i) (range i) := by
      intro z hz
      exact curve_in_submanifold hi hr hclosed hv h (hflow z) (by simpa only [h0] using hz) t
    intro t
    exact Subset.antisymm (hs t).image_subset fun z hz => ⟨φ (-t) z, hs (-t) hz, hinv t z⟩

omit [IsManifold 𝓘(ℝ,A) 1 Y] [IsManifold 𝓘(ℝ,B) 1 X] in
/-- A closed embedded submanifold has the requisite local retractions.
They are obtained in adapted charts by the first projection. -/
theorem retractions_of_closedImmersion (hi : Manifold.IsImmersion 𝓘(ℝ,A) 𝓘(ℝ,B) 2 i)
    (hc : Topology.IsClosedEmbedding i) : LocalRetractions A B i := by
  intro y
  let h := hi.isImmersionAt y
  let L := (ContinuousLinearMap.fst ℝ A h.complement).comp h.equiv.symm.toContinuousLinearMap
  let r := h.domChart.symm ∘ L ∘ h.codChart
  have he (z : Y) (hz : z ∈ h.domChart.source) : L (h.codChart (i z)) = h.domChart z := by
    have hsource : z ∈ (h.domChart.extend 𝓘(ℝ,A)).source := by simpa using hz
    have ha := h.writtenInCharts ((h.domChart.extend 𝓘(ℝ,A)).map_source hsource)
    change h.codChart (i (h.domChart.symm (h.domChart z))) = h.equiv (h.domChart z,0) at ha
    rw [h.domChart.left_inv hz] at ha
    change (h.equiv.symm (h.codChart (i z))).1 = h.domChart z
    rw [ha,h.equiv.symm_apply_apply]
  have hl (z : Y) (hz : z ∈ h.domChart.source) : r (i z) = z := by
    change h.domChart.symm (L (h.codChart (i z))) = z
    rw [he z hz,h.domChart.left_inv hz]
  refine ⟨r, ?_, ?_⟩
  · filter_upwards [h.domChart.open_source.mem_nhds h.mem_domChart_source] with z hz
    refine ⟨hl z hz, ?_⟩
    have hm : L (h.codChart (i z)) ∈ h.domChart.target := by
      rw [he z hz]
      exact h.domChart.map_source hz
    have hd := contMDiffAt_of_mem_maximalAtlas h.codChart_mem_maximalAtlas
      (show i z ∈ h.codChart.source from h.source_subset_preimage_source hz)
    exact (contMDiffAt_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas hm).comp (i z)
      (L.contMDiffAt.comp (i z) hd)
  · have ho := (hc.isClosedMap _ h.domChart.open_source.isClosed_compl).isOpen_compl
    have hm : i y ∈ (i '' h.domChart.sourceᶜ)ᶜ := by
      rintro ⟨z,hz,heq⟩
      exact hz ((hc.injective heq).symm ▸ h.mem_domChart_source)
    filter_upwards [ho.mem_nhds hm] with x hx
    rintro ⟨z,rfl⟩
    exact congrArg i (hl z (by by_contra hez; exact hx ⟨z,hez,rfl⟩))

/-- Stabilizer criterion on a closed embedded submanifold, with no
retraction or regularity assumptions on the restricted field. -/
theorem closedImmersion_stabilizer_iff [CompleteSpace A]
    (hi : Manifold.IsImmersion 𝓘(ℝ,A) 𝓘(ℝ,B) 2 i)
    (hc : Topology.IsClosedEmbedding i)
    (hv : CMDiff 1 (fun x => (⟨x,V x⟩ : TangentBundle 𝓘(ℝ,B) X)))
    (φ : ℝ → X → X) (h0 : ∀ z, φ 0 z = z)
    (hinv : ∀ t z, φ t (φ (-t) z) = z)
    (hflow : ∀ z, IsMIntegralCurve (fun t => φ t z) V) :
    (∀ t, φ t '' range i = range i) ↔
      ∀ y, ∃ w, mfderiv 𝓘(ℝ,A) 𝓘(ℝ,B) i y w = V (i y) :=
  stabilizer_iff_tangent (hi.contMDiff.of_le (by norm_num)) (retractions_of_closedImmersion hi hc)
    hc.isClosed_range hv φ h0 hinv hflow

section Associated

variable {𝔤 T : Type*} [AddCommGroup 𝔤] [Module ℝ 𝔤] [AddCommGroup T] [Module ℝ T]

omit [IsManifold 𝓘(ℝ,A) 1 Y] [IsManifold 𝓘(ℝ,B) 1 X] in
/-- Local gauge form of `prop:higgs_subbundle_subfib` and
`prop:flat_subbundle_subfib`. For a holomorphic inclusion the Dolbeault
term vanishes. The remaining Higgs coefficient has zero normal class.
For a flat reduction the second assertion is the normal class of the
difference between the derivative of the inclusion and the lifted vector.
Quantification over all base vectors and vertical vectors allows
nonhorizontal lifts of the source vector.

Here `a` is the coefficient of either principal form at the chosen base
point and `φ ξ t` acts as exp(-tξ). Membership in the infinitesimal
stabilizer is expressed by invariance under the entire one-parameter group. -/
theorem associated_normal_zero (hi : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,B) 1 i)
    (hr : LocalRetractions A B i)
    (τ : 𝔤 → (x : X) → TangentSpace 𝓘(ℝ,B) x)
    (φ : 𝔤 → ℝ → X → X) (h0 : ∀ ξ z, φ ξ 0 z = z)
    (hflow : ∀ ξ z, IsMIntegralCurve (fun t => φ ξ t z) (τ ξ))
    (a : T →ₗ[ℝ] 𝔤) (hstab : ∀ v t, φ (a v) t '' range i = range i)
    (y : Y) (v : T) (w : TangentSpace 𝓘(ℝ,A) y) :
    let d := (mfderiv 𝓘(ℝ,A) 𝓘(ℝ,B) i y).toLinearMap
    d.range.mkQ (τ (a v) (i y)) = 0 ∧
    d.range.mkQ (d w - τ (a v) (i y)) = 0 := by
  obtain ⟨z,hz⟩ := tangent_of_invariant_curve hi hr (hflow (a v) (i y)) (h0 _ _)
    (Eventually.of_forall fun t => (hstab v t).subset ⟨i y, mem_range_self y, rfl⟩)
  dsimp only
  constructor
  · exact (Submodule.Quotient.mk_eq_zero _).2 ⟨z, hz⟩
  · apply (Submodule.Quotient.mk_eq_zero _).2
    exact ⟨w - z, by rw [map_sub]; exact congrArg (_ - ·) hz⟩

variable (τ : 𝔤 → (x : X) → TangentSpace 𝓘(ℝ,B) x)
  (φ : 𝔤 → ℝ → X → X)
  (h0 : ∀ ξ z, φ ξ 0 z = z)
  (hflow : ∀ ξ z, IsMIntegralCurve (fun t => φ ξ t z) (τ ξ))
  (𝔥 : Submodule ℝ 𝔤)
  (hstab : ∀ ξ ∈ 𝔥, ∀ t, φ ξ t '' range i = range i)

include h0 hflow hstab
omit [IsManifold 𝓘(ℝ,A) 1 Y] [IsManifold 𝓘(ℝ,B) 1 X] in
/-- Proposition `prop:higgs_subbundle_subfib`, in a holomorphic gauge
of the reduction. For the inclusion (s,y) ↦ (s,i(y)) the (0,1)
coefficient is zero. Its Higgs coefficient, with the minus sign in
D″, is tangent whenever the principal coefficient lies in 𝔥. -/
theorem associated_higgs (hi : Manifold.IsImmersion 𝓘(ℝ,A) 𝓘(ℝ,B) 2 i)
    (hc : Topology.IsClosedEmbedding i)
    (θ : T →ₗ[ℝ] 𝔤) (hθ : ∀ v, θ v ∈ 𝔥) (y : Y) (v : T) :
    let d := (mfderiv 𝓘(ℝ,A) 𝓘(ℝ,B) i y).toLinearMap
    d.range.mkQ (0 - τ (θ v) (i y)) = 0 := by
  have h := associated_normal_zero (hi.contMDiff.of_le (by norm_num))
    (retractions_of_closedImmersion hi hc) τ φ h0 hflow θ (fun w => hstab _ (hθ w)) y v 0
  simpa only [map_zero] using h.2

omit [IsManifold 𝓘(ℝ,A) 1 Y] [IsManifold 𝓘(ℝ,B) 1 X] in
/-- Proposition `prop:flat_subbundle_subfib`, in a smooth gauge of the
reduction. Horizontal lifts lie in the image of the product differential
id × di. The full vertical defect has zero class for all source lifts. -/
theorem associated_flat (hi : Manifold.IsImmersion 𝓘(ℝ,A) 𝓘(ℝ,B) 2 i)
    (hc : Topology.IsClosedEmbedding i)
    (D : T →ₗ[ℝ] 𝔤) (hD : ∀ v, D v ∈ 𝔥) (y : Y) (v : T) :
    let d := (mfderiv 𝓘(ℝ,A) 𝓘(ℝ,B) i y).toLinearMap
    (v, τ (D v) (i y)) ∈ ((LinearMap.id : T →ₗ[ℝ] T).prodMap d).range ∧
    ∀ w, d.range.mkQ (d w - τ (D v) (i y)) = 0 := by
  have h := associated_normal_zero (hi.contMDiff.of_le (by norm_num))
    (retractions_of_closedImmersion hi hc) τ φ h0 hflow D (fun w => hstab _ (hD w)) y v
  obtain ⟨w,hw⟩ := (Submodule.Quotient.mk_eq_zero _).1 (h 0).1
  exact ⟨⟨(v,w),Prod.ext rfl hw⟩, fun z => (h z).2⟩

end Associated

end NonlinearBKNMorphism.Subfibrations
