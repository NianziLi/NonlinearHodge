import ComplexFiberBundle.Geometry.ComplexBundles.UnderlyingRealManifold
import ComplexFiberBundle.Geometry.AdaptedFrames.AtlasTransitionDerivative
import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-! # Smooth vertical tangent bundle of a holomorphic submersion -/

noncomputable section

open Bundle Filter Set Topology
open scoped Manifold Topology ContDiff

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas

open CoverDolbeault

universe u

variable {X S E B V ι : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι} (k : Atlas (E := E) (B := B) f U V)

/-- The fibers of the relative tangent bundle, with the subspace
topologies inherited from the tangent spaces of the total space. -/
abbrev VerticalFiber (f : X → S) (x : X) : Type u :=
  TangentSequence.Vertical (E := E) (B := B) f x

local notation "Vert" => VerticalFiber (E := E) (B := B) f

/-- The differential of an adapted chart identifies the actual kernel
of the projection with the vertical coordinate space. -/
def verticalChartEquiv (i : ι) (x : U.U i) : Vert x.val ≃L[ℂ] V := by
  let D := k.totalD i x
  let lift (v : V) : Vert x.val := ⟨D.symm (0,v),by
    apply (k.baseD i x).injective
    erw [← k.base_block i x,map_zero]
    exact congrArg Prod.fst (D.apply_symm_apply (0,v))⟩
  let e : Vert x.val ≃ₗ[ℂ] V :=
    { toFun := fun v => (D v.val).2
      invFun := lift
      map_add' := fun v w => congrArg Prod.snd (D.map_add v.val w.val)
      map_smul' := fun c v => congrArg Prod.snd (D.map_smul c v.val)
      left_inv := fun v => by
        apply Subtype.ext
        change D.symm (0,(D v.val).2) = v.val
        have base : (D v.val).1 = 0 := by
          erw [k.base_block i x,v.property,map_zero]
        erw [show ((0 : B),(D v.val).2) = D v.val from Prod.ext base.symm rfl,D.symm_apply_apply]
      right_inv := fun v => congrArg Prod.snd (D.apply_symm_apply (0,v)) }
  letI : FiniteDimensional ℂ (Vert x.val) :=
    FiniteDimensional.of_surjective e.symm.toLinearMap e.symm.surjective
  exact e.toContinuousLinearEquiv

@[simp] theorem verticalChartEquiv_apply (i : ι) (x : U.U i) (v : Vert x.val) :
    k.verticalChartEquiv i x v = (k.totalD i x v.val).2 := rfl

@[simp] theorem verticalChartEquiv_symm_val (i : ι) (x : U.U i) (v : V) :
    ((k.verticalChartEquiv i x).symm v).val = (k.totalD i x).symm (0,v) := rfl

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]

omit [FiniteDimensional ℂ V] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] in
/-- A chart and its inverse are differentiable on their respective
open domains. -/
theorem chart_mdifferentiable (hinv : k.InverseHolomorphic) (i : ι) :
    (k.chart i).MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,B × V) := by
  constructor
  · intro x hx
    have hu : x ∈ U.U i := by simpa only [k.source i] using! hx
    exact (k.total_chart_derivative i ⟨x,hu⟩).mdifferentiableAt.mdifferentiableWithinAt
  · intro z hz
    have hx := (k.chart i).map_target hz
    have hu : (k.chart i).symm z ∈ U.U i := by simpa only [k.source i] using! hx
    have h := hinv i ⟨(k.chart i).symm z,hu⟩
    rw [Subtype.coe_mk,(k.chart i).right_inv hz] at h
    exact h.mdifferentiableWithinAt

/-- The vertical block of the actual coordinate change, on the overlap
of two adapted charts. -/
def verticalChange (i j : ι) (x : X) : V →L[ℝ] V :=
  (ContinuousLinearMap.snd ℝ B V).comp
    ((fderiv ℝ ((k.chart j) ∘ (k.chart i).symm) (k.chart i x)).comp
      (ContinuousLinearMap.inr ℝ B V))

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ B] in
/-- The vertical matrix of the coordinate change equals the change of
frames on ker df. -/
theorem verticalChange_apply (hinv : k.InverseHolomorphic)
    (i j : ι) {x : X} (hi : x ∈ U.U i) (hj : x ∈ U.U j) (v : V) :
    k.verticalChange i j x v =
      k.verticalChartEquiv j ⟨x,hj⟩ ((k.verticalChartEquiv i ⟨x,hi⟩).symm v) := by
  have matrix := DFunLike.congr_fun ((k.transition_derivative hinv i j ⟨x,hi⟩ hj).restrictScalars ℝ).fderiv (0,v)
  rw [verticalChartEquiv_apply,verticalChartEquiv_symm_val]
  exact congrArg (fun z : B × V => z.2) matrix

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 X]

/-- The adapted chart, regarded as a real chart, is smooth on its
source by complex differentiability in the preferred chart. -/
theorem verticalBundle_chart_real_smooth (hinv : k.InverseHolomorphic)
    (i : ι) {x : X} (hx : x ∈ (k.chart i).source) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,B × V) ∞ (k.chart i) x := by
  let a := chartAt E x
  let z := a x
  have xmem : x ∈ a.source := mem_chart_source E x
  have zmem : z ∈ a.target := a.map_source xmem
  have near : ∀ᶠ y in 𝓝 z, y ∈ a.target ∧ a.symm y ∈ (k.chart i).source := by
    have eq : a.symm z = x := a.left_inv xmem
    have nearTarget : ∀ᶠ y in 𝓝 z, y ∈ a.target := a.open_target.mem_nhds zmem
    have nearSource : ∀ᶠ y in 𝓝 z, a.symm y ∈ (k.chart i).source := by
      apply (a.symm.continuousAt zmem).eventually
      rw [eq]
      exact (k.chart i).open_source.mem_nhds hx
    exact nearTarget.and nearSource
  have d : ∀ᶠ y in 𝓝 z, DifferentiableAt ℂ ((k.chart i) ∘ a.symm) y := by
    filter_upwards [near] with y hy
    exact mdifferentiableAt_iff_differentiableAt.mp
      (((k.chart_mdifferentiable hinv i).mdifferentiableAt hy.2).comp y
        ((mdifferentiable_chart (I := 𝓘(ℂ,E)) x).mdifferentiableAt_symm hy.1))
  have : CompleteSpace B := FiniteDimensional.completeSpace ℂ B
  have : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  have h := MultiComplexRegularity.contDiffAt_of_eventually_differentiableAt d
  refine contMDiffAt_iff.mpr ⟨(k.chart i).continuousAt hx,?_⟩
  simpa [a,z,mfld_simps] using h.contDiffWithinAt (s := range 𝓘(ℝ,E))

/-- The real vertical transition matrices are smooth because they are
blocks of the differential of a holomorphic chart change. -/
theorem contMDiffOn_verticalChange (hinv : k.InverseHolomorphic) (i j : ι) :
    ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,V →L[ℝ] V) ∞ (k.verticalChange i j)
      ((U.U i : Set X) ∩ U.U j) := by
  intro x hx
  let overlap := (k.chart i).symm.trans (k.chart j)
  have d : DifferentiableOn ℂ ((k.chart j) ∘ (k.chart i).symm) overlap.source :=
    mdifferentiableOn_iff_differentiableOn.mp
      (((k.chart_mdifferentiable hinv i).symm.trans (k.chart_mdifferentiable hinv j)).1)
  have hi : x ∈ (k.chart i).source := (k.source i).symm ▸ hx.1
  have hj : x ∈ (k.chart j).source := (k.source j).symm ▸ hx.2
  have hx' : k.chart i x ∈ overlap.source := by
    change k.chart i x ∈ (k.chart i).target ∩ (k.chart i).symm ⁻¹' (k.chart j).source
    exact ⟨(k.chart i).map_source hi,by simpa only [mem_preimage,(k.chart i).left_inv hi] using hj⟩
  have : CompleteSpace B := FiniteDimensional.completeSpace ℂ B
  have : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  have hd := MultiComplexRegularity.differentiableOn_contDiffOn_real overlap.open_source d
  have hd' := hd.fderiv_of_isOpen overlap.open_source (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)
  have smooth := (hd'.contDiffAt (overlap.open_source.mem_nhds hx')).contMDiffAt
  have sm := smooth.comp x (k.verticalBundle_chart_real_smooth hinv i hi)
  exact (contMDiffAt_const.clm_comp (sm.clm_comp contMDiffAt_const)).contMDiffWithinAt

/-- The open product trivialization defined by the actual adapted
vertical derivative. -/
def verticalPretrivialization (i : ι) : Pretrivialization V (TotalSpace.proj : TotalSpace V Vert → X) := by
  classical
  refine {
    toFun := fun p => (p.proj,if h : p.proj ∈ U.U i then k.verticalChartEquiv i ⟨p.proj,h⟩ p.snd else 0)
    invFun := fun p => ⟨p.1,if h : p.1 ∈ U.U i then (k.verticalChartEquiv i ⟨p.1,h⟩).symm p.2 else 0⟩
    source := TotalSpace.proj ⁻¹' (U.U i : Set X)
    target := (U.U i : Set X) ×ˢ univ
    map_source' := fun p hp => ⟨hp,mem_univ _⟩
    map_target' := fun p hp => hp.1
    left_inv' := ?_
    right_inv' := ?_
    open_target := (U.U i).isOpen.prod isOpen_univ
    baseSet := U.U i
    open_baseSet := (U.U i).isOpen
    source_eq := rfl
    target_eq := rfl
    proj_toFun := fun _ _ => rfl }
  · rintro ⟨x,v⟩ hx
    change x ∈ U.U i at hx
    simp only [dif_pos hx,ContinuousLinearEquiv.symm_apply_apply]
  · rintro ⟨x,v⟩ hx
    have h : x ∈ U.U i := hx.1
    simp only [dif_pos h,ContinuousLinearEquiv.apply_symm_apply]

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B]
  [FiniteDimensional ℂ B] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 X] in
theorem verticalPretrivialization_apply (i : ι) {x : X} (hx : x ∈ U.U i) (v : Vert x) :
    k.verticalPretrivialization i (TotalSpace.mk' V x v) = (x,k.verticalChartEquiv i ⟨x,hx⟩ v) := by
  classical
  change (x,(if h : x ∈ U.U i then k.verticalChartEquiv i ⟨x,h⟩ v else 0)) = _
  rw [dif_pos hx]

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B]
  [FiniteDimensional ℂ B] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 X] in
theorem verticalPretrivialization_symm (i : ι) {x : X} (hx : x ∈ U.U i) (v : V) :
    (k.verticalPretrivialization i).symm x v = (k.verticalChartEquiv i ⟨x,hx⟩).symm v := by
  apply (k.verticalChartEquiv i ⟨x,hx⟩).injective
  have h := (k.verticalPretrivialization i).apply_mk_symm hx v
  rw [k.verticalPretrivialization_apply i hx] at h
  exact (congrArg Prod.snd h).trans ((k.verticalChartEquiv i ⟨x,hx⟩).apply_symm_apply v).symm

instance verticalPretrivialization_isLinear (i : ι) : (k.verticalPretrivialization i).IsLinear ℝ where
  linear x hx := by
    have h := ((k.verticalChartEquiv i ⟨x,hx⟩).toLinearEquiv.restrictScalars ℝ).toLinearMap.isLinear
    convert h using 1
    funext v
    exact congrArg Prod.snd (k.verticalPretrivialization_apply i hx v)

/-- The actual vertical tangent spaces form a real vector bundle,
constructed directly from the Jacobians of the adapted charts. -/
def verticalPrebundle (hinv : k.InverseHolomorphic) : VectorPrebundle ℝ V Vert where
  pretrivializationAtlas := range k.verticalPretrivialization
  pretrivialization_linear' := by
    rintro _ ⟨i,rfl⟩
    infer_instance
  pretrivializationAt x := k.verticalPretrivialization (Classical.choose (U.covers x))
  mem_base_pretrivializationAt x := Classical.choose_spec (U.covers x)
  pretrivialization_mem_atlas x := mem_range_self _
  exists_coordChange := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    refine ⟨k.verticalChange i j,(k.contMDiffOn_verticalChange hinv i j).continuousOn,?_⟩
    intro x hx v
    rw [k.verticalPretrivialization_symm i hx.1, k.verticalPretrivialization_apply j hx.2]
    exact k.verticalChange_apply hinv i j hx.1 hx.2 v
  totalSpaceMk_isInducing := by
    intro x
    let i := Classical.choose (U.covers x)
    have hx : x ∈ U.U i := Classical.choose_spec (U.covers x)
    have hh : IsInducing (fun v : Vert x => (x,k.verticalChartEquiv i ⟨x,hx⟩ v)) :=
      isInducing_const_prod.mpr (k.verticalChartEquiv i ⟨x,hx⟩).toHomeomorph.isInducing
    convert hh using 1
    exact funext fun v => k.verticalPretrivialization_apply i hx v

/-- With the bundle topology supplied by the adapted charts, the
transition matrices define a smooth real vector bundle. -/
instance verticalPrebundle_isContMDiff (hinv : k.InverseHolomorphic) :
    (k.verticalPrebundle hinv).IsContMDiff 𝓘(ℝ,E) ∞ where
  exists_contMDiffCoordChange := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    refine ⟨k.verticalChange i j,k.contMDiffOn_verticalChange hinv i j,?_⟩
    intro x hx v
    rw [k.verticalPretrivialization_symm i hx.1, k.verticalPretrivialization_apply j hx.2]
    exact k.verticalChange_apply hinv i j hx.1 hx.2 v

/-- Smooth vector bundle instance on the manifold's actual vertical
tangent fibers. -/
theorem verticalTangent_contMDiffVectorBundle (hinv : k.InverseHolomorphic) :
    let p := k.verticalPrebundle hinv
    letI := p.totalSpaceTopology
    letI := p.toFiberBundle
    letI := p.toVectorBundle
    ContMDiffVectorBundle ∞ V Vert 𝓘(ℝ,E) :=
  (k.verticalPrebundle hinv).contMDiffVectorBundle 𝓘(ℝ,E)

/-- An adapted chart gives a trivialization in the constructed bundle atlas. -/
def verticalTrivialization (hinv : k.InverseHolomorphic) (i : ι) :
    let p := k.verticalPrebundle hinv
    letI := p.totalSpaceTopology
    Bundle.Trivialization V (TotalSpace.proj : TotalSpace V Vert → X) :=
  (k.verticalPrebundle hinv).trivializationOfMemPretrivializationAtlas (mem_range_self i)

section FiberNorm

-- Use the model norm only to construct the normed structure on each kernel.
local instance verticalTangentNorm (x : X) : NormedAddCommGroup (TangentSpace 𝓘(ℂ,E) x) :=
  inferInstanceAs (NormedAddCommGroup E)

/-- The real normed-space structure uses the same scalar action on the
kernel as the underlying real module of the complex tangent. -/
def verticalFiberRealNormedSpace (x : X) : NormedSpace ℝ (Vert x) :=
  { (inferInstance : Module ℝ (Vert x)) with
    norm_smul_le := fun r v => by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
      let w : E := v.val
      change ‖(r : ℂ) • w‖ ≤ ‖r‖ * ‖w‖
      rw [norm_smul,Complex.norm_real] }

end FiberNorm

/-- Dolbeault multiplication by i on the actual vertical tangent. -/
def verticalComplexI (x : X) : Vert x →L[ℝ] Vert x :=
  Complex.I • ContinuousLinearMap.id ℝ (Vert x)

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B]
  [FiniteDimensional ℂ B] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 X] in
theorem verticalComplexI_square (x : X) (v : Vert x) :
    verticalComplexI (f := f) x (verticalComplexI (f := f) x v) = -v := by
  change Complex.I • (Complex.I • v) = -v
  rw [smul_smul,Complex.I_mul_I,neg_one_smul]

/-- Dolbeault multiplication by i has constant matrix in every
adapted trivialization and is therefore a smooth bundle endomorphism. -/
theorem verticalComplexI_contMDiffInCoordinates (hinv : k.InverseHolomorphic) :
    let p := k.verticalPrebundle hinv
    letI := p.totalSpaceTopology
    letI := p.toFiberBundle
    letI := p.toVectorBundle
    ∀ x : X, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,V →L[ℝ] V) ∞
      (fun y => ContinuousLinearMap.inCoordinates V Vert V Vert x y x y (verticalComplexI (f := f) y)) x := by
  intro p x
  letI := p.totalSpaceTopology
  letI := p.toFiberBundle
  letI := p.toVectorBundle
  let i := Classical.choose (U.covers x)
  have hx : x ∈ U.U i := Classical.choose_spec (U.covers x)
  let e := trivializationAt V Vert x
  have he : e.baseSet = U.U i := rfl
  have eq : ∀ᶠ y in 𝓝 x,
      ContinuousLinearMap.inCoordinates V Vert V Vert x y x y (verticalComplexI (f := f) y) =
        Complex.I • ContinuousLinearMap.id ℝ V := by
    filter_upwards [(U.U i).isOpen.mem_nhds hx] with y hy
    have hy' : y ∈ e.baseSet := he.symm ▸ hy
    rw [ContinuousLinearMap.inCoordinates_eq hy' hy']
    apply ContinuousLinearMap.ext
    intro v
    let l := e.continuousLinearEquivAt ℝ y hy'
    have same (w : Vert y) : l w = k.verticalChartEquiv i ⟨y,hy⟩ w := by
      change (k.verticalPretrivialization i (TotalSpace.mk' V y w)).2 = _
      exact congrArg Prod.snd (k.verticalPretrivialization_apply i hy w)
    change l (Complex.I • l.symm v) = Complex.I • v
    rw [same, map_smul, ← same, l.apply_symm_apply]
  exact contMDiffAt_const.congr_of_eventuallyEq eq

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas

namespace NonlinearHodge.PaperGeometry.Submersion

open AdaptedFrames.Atlas

universe u
variable {E B X S V : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) 1 X]
  [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]

/-- Every finite-dimensional holomorphic submersion has a smooth
vertical tangent bundle, with the actual kernels as its fibers. -/
theorem exists_smoothVerticalPrebundle {f : X → S}
    (hf : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,B) f)
    (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,B) f x))
    (dim : Module.finrank ℂ V = Module.finrank ℂ E - Module.finrank ℂ B) :
    ∃ p : VectorPrebundle ℝ V (VerticalFiber (E := E) (B := B) f), p.IsContMDiff 𝓘(ℝ,E) ∞ := by
  obtain ⟨U,k,hinv⟩ := holomorphic_submersion_atlas hf surj dim
  exact ⟨k.verticalPrebundle hinv,k.verticalPrebundle_isContMDiff hinv⟩

end NonlinearHodge.PaperGeometry.Submersion

