import NonlinearBKNMorphism.Algebra.LieTheory.CartanProductDifferentialRank
import NonlinearBKNMorphism.Algebra.LieTheory.RealFormDifferentialExtension
import NonlinearBKNMorphism.Algebra.LieTheory.CentralCompactImaginaryReturn
import NonlinearBKNMorphism.Geometry.ComplexBundles.UnderlyingRealManifold
import NonlinearBKNMorphism.Geometry.FlatBundles.HolomorphicMonodromy
import Mathlib.Geometry.Manifold.Algebra.LieGroup

noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open NzLean.NonlinearHarmonicMetrics.CartanProductDifferentialRank
open NzLean.Algebra.RealFormDifferentialExtension (coordMap unitCoord differential)

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

section Slice
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Group H] [TopologicalSpace H]
  [ChartedSpace E H] [IsTopologicalGroup H] [LieGroup 𝓘(ℝ,E) ∞ H]

/-- Local ambient coordinates adapted to a subgroup, with the exponential
    defined on all vectors of its tangent subspace. -/
private structure RealSlice (K : Subgroup H) (D : Submodule ℝ E) where
  e : OpenPartialHomeomorph E H
  zero : (0 : E) ∈ e.source
  one : e 0 = 1
  inside : ∀ v : D, e v ∈ K
  back : ∀ y ∈ e.target, y ∈ K → e.symm y ∈ D
  proj : E →L[ℝ] D
  retract : ∀ v : D, proj v = v
  smooth : ∀ v ∈ e.source, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e v
  smoothInv : ∀ y ∈ e.target, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm y

namespace RealSlice
variable {K : Subgroup H} {D : Submodule ℝ E} (B : RealSlice K D)

private def readAt (k : K) (y : H) : D := B.proj (B.e.symm ((k : H)⁻¹ * y))
private def pointAt (k : K) (v : D) : K :=
  ⟨(k : H) * B.e v, K.mul_mem k.property (B.inside v)⟩

omit [IsTopologicalGroup H] in
private theorem smooth_read (k : K) (y : H) (hy : (k : H)⁻¹ * y ∈ B.e.target) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,D) ∞ (B.readAt k) y := by
  have hm : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun a : H => (k : H)⁻¹ * a) y :=
    contMDiffAt_const.mul contMDiffAt_id
  have hp : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,D) ∞ B.proj :=
    contMDiff_iff_contDiff.mpr B.proj.contDiff
  exact (hp _).comp y ((B.smoothInv _ hy).comp y hm)

omit [IsTopologicalGroup H] in
private theorem smooth_point (k : K) (v : D) (hv : (v : E) ∈ B.e.source) :
    ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ (fun u => (B.pointAt k u : H)) v := by
  have h : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ (Subtype.val : D → E) :=
    contMDiff_iff_contDiff.mpr D.subtypeL.contDiff
  exact contMDiffAt_const.mul ((B.smooth _ hv).comp v (h v))

private def localChart (k : K) : OpenPartialHomeomorph K D where
  toFun y := B.readAt k y
  invFun := B.pointAt k
  source := (fun y : K => (k : H)⁻¹ * (y : H)) ⁻¹' B.e.target
  target := (Subtype.val : D → E) ⁻¹' B.e.source
  map_source' := by
    intro y hy
    let q := (k : H)⁻¹ * (y : H)
    let u : D := ⟨B.e.symm q, B.back q hy (K.mul_mem (K.inv_mem k.property) y.property)⟩
    change (B.proj (u : E) : E) ∈ B.e.source
    rw [B.retract]
    exact B.e.map_target hy
  map_target' := by
    intro v hv
    change (k : H)⁻¹ * ((k : H) * B.e v) ∈ B.e.target
    rw [inv_mul_cancel_left]
    exact B.e.map_source hv
  left_inv' := by
    intro y hy
    let q := (k : H)⁻¹ * (y : H)
    let u : D := ⟨B.e.symm q, B.back q hy (K.mul_mem (K.inv_mem k.property) y.property)⟩
    apply Subtype.ext
    change (k : H) * B.e (B.proj (u : E)) = (y : H)
    rw [B.retract]
    change (k : H) * B.e (B.e.symm q) = (y : H)
    rw [B.e.right_inv (show q ∈ B.e.target from hy)]
    exact mul_inv_cancel_left _ _
  right_inv' := by
    intro v hv
    change B.proj (B.e.symm ((k : H)⁻¹ * ((k : H) * B.e v))) = v
    rw [inv_mul_cancel_left,B.e.left_inv (show (v : E) ∈ B.e.source from hv),B.retract]
  open_source := B.e.open_target.preimage (continuous_const.mul continuous_subtype_val)
  open_target := B.e.open_source.preimage continuous_subtype_val
  continuousOn_toFun := by
    intro h hh
    exact ((B.smooth_read k (h : H) hh).continuousAt.comp
      continuous_subtype_val.continuousAt).continuousWithinAt
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply continuous_induced_rng.mpr
    have hc : ContinuousOn (fun v => (B.pointAt k v : H))
        ((Subtype.val : D → E) ⁻¹' B.e.source) :=
      fun v hv => (B.smooth_point k v hv).continuousAt.continuousWithinAt
    exact continuousOn_iff_continuous_domRestrict.mp hc

private abbrev charts : ChartedSpace D K where
  atlas := Set.range B.localChart
  chartAt := B.localChart
  mem_chart_source k := by
    change (k : H)⁻¹ * k ∈ B.e.target
    rw [inv_mul_cancel,← B.one]
    exact B.e.map_source B.zero
  chart_mem_atlas k := ⟨k,rfl⟩

private theorem manifold :
    letI := B.charts
    IsManifold 𝓘(ℝ,D) ∞ K := by
  let := B.charts
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨i,rfl⟩ := (show e ∈ Set.range B.localChart from he)
  obtain ⟨j,rfl⟩ := (show e' ∈ Set.range B.localChart from he')
  intro v hv
  have hs := (B.smooth_read j (B.pointAt i v : H) hv.1.2).comp v
    (B.smooth_point i v hv.1.1)
  exact (contMDiffAt_iff_contDiffAt.mp hs).contDiffWithinAt

private theorem inclusion :
    letI := B.charts
    ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ K.subtype := by
  let := B.charts
  let : IsManifold 𝓘(ℝ,D) ∞ K := B.manifold
  intro k
  let e := chartAt D k
  have hk : k ∈ e.source := mem_chart_source D k
  have hc : ContMDiffOn 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ e e.source := contMDiffOn_chart
  have hh := (B.smooth_point k (e k) (e.map_source hk)).comp k
    (hc.contMDiffAt (e.open_source.mem_nhds hk))
  apply hh.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hk] with h hm
  exact congrArg Subtype.val (e.left_inv hm).symm

private theorem smooth_into {D' F X : Type} [NormedAddCommGroup D']
    [NormedSpace ℝ D'] [TopologicalSpace F] [TopologicalSpace X] [ChartedSpace F X]
    {I : ModelWithCorners ℝ D' F} {f : X → K}
    (hf : ContMDiff I 𝓘(ℝ,E) ∞ (fun x => (f x : H))) :
    letI := B.charts
    ContMDiff I 𝓘(ℝ,D) ∞ f := by
  let := B.charts
  let : IsManifold 𝓘(ℝ,D) ∞ K := B.manifold
  have hc : Continuous f := continuous_induced_rng.mpr hf.continuous
  intro x
  let k := f x
  let e := chartAt D k
  have hk : k ∈ e.source := mem_chart_source D k
  have hs : ContMDiffOn 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ e.symm e.target := contMDiffOn_chart_symm
  have hu : ContMDiffAt I 𝓘(ℝ,D) ∞ (fun y => e (f y)) x :=
    by
      have hh := (B.smooth_read k (f x : H) hk).comp x (hf x)
      exact hh
  have hd := (hs.contMDiffAt (e.open_target.mem_nhds (e.map_source hk))).comp x hu
  apply hd.congr_of_eventuallyEq
  filter_upwards [(hc.tendsto x).eventually (e.open_source.mem_nhds hk)] with y hy
  exact (e.left_inv hy).symm

private theorem lie :
    letI := B.charts
    LieGroup 𝓘(ℝ,D) ∞ K := by
  let := B.charts
  let : IsManifold 𝓘(ℝ,D) ∞ K := B.manifold
  have hi : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ (Subtype.val : K → H) := B.inclusion
  have hm : ContMDiff (𝓘(ℝ,D).prod 𝓘(ℝ,D)) 𝓘(ℝ,D) ∞
      (fun p : K × K => p.1 * p.2) :=
    B.smooth_into (f := fun p : K × K => p.1 * p.2)
      ((hi.comp contMDiff_fst).mul (hi.comp contMDiff_snd))
  have hn : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ (fun k : K => k⁻¹) :=
    B.smooth_into (f := fun k : K => k⁻¹) hi.inv
  exact { contMDiff_mul := hm, contMDiff_inv := hn }

private theorem derivative
    (hd : HasFDerivAt (chartAt E (1 : H) ∘ B.e) (ContinuousLinearMap.id ℝ E) 0) :
    letI := B.charts
    ∀ v : D, NzLean.Algebra.RealFormDifferentialExtension.differential D E K.subtype v =
      (v : E) := by
  let := B.charts
  have hu : unitCoord D K = 0 := by
    change B.proj (B.e.symm ((1 : H)⁻¹ * 1)) = 0
    rw [inv_one,one_mul,← B.one,B.e.left_inv B.zero,map_zero]
  have he : coordMap D E K.subtype = chartAt E (1 : H) ∘ B.e ∘ (Subtype.val : D → E) := by
    funext v
    change chartAt E (1 : H) (1 * B.e v) = _
    rw [one_mul]
    rfl
  have hder : HasFDerivAt (chartAt E (1 : H) ∘ B.e) (ContinuousLinearMap.id ℝ E)
      (D.subtypeL 0) := by rw [map_zero]; exact hd
  intro v
  rw [NzLean.Algebra.RealFormDifferentialExtension.differential,hu,he]
  exact DFunLike.congr_fun (hder.comp (0 : D) D.subtypeL.hasFDerivAt).fderiv v

end RealSlice
end Slice

variable {G : ComplexManifold.{0}} [Group G.carrier]
    [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier] [IsTopologicalGroup G.carrier]

omit [IsTopologicalGroup G.carrier] in
private theorem inverse_smooth {f : G.carrier → G.model} {g : G.carrier}
    (hf : ∀ᶠ y in 𝓝 g, MDifferentiableAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) f y) :
    ContMDiffAt 𝓘(ℝ,G.model) 𝓘(ℝ,G.model) ∞ f g := by
  let : CompleteSpace G.model := FiniteDimensional.completeSpace ℂ _
  let a := chartAt G.model g
  have h : g ∈ a.source := mem_chart_source _ _
  have ht : Tendsto a.symm (𝓝 (a g)) (𝓝 g) := by
    simpa only [a.left_inv h] using (a.symm.continuousAt (a.map_source h)).tendsto
  have hdiff : ∀ᶠ x in 𝓝 (a g), DifferentiableAt ℂ (f ∘ a.symm) x := by
    filter_upwards [a.open_target.mem_nhds (a.map_source h),ht.eventually hf] with x hx hy
    have da := (mdifferentiable_chart (I := 𝓘(ℂ,G.model)) g).mdifferentiableAt_symm hx
    exact mdifferentiableAt_iff_differentiableAt.mp (hy.comp x da)
  have r := MultiComplexRegularity.contDiffAt_of_eventually_differentiableAt hdiff
  apply contMDiffAt_iff.mpr
  exact ⟨hf.self_of_nhds.continuousAt, by
    simpa [a,mfld_simps] using r.contDiffWithinAt (s := range 𝓘(ℝ,G.model))⟩

omit [IsTopologicalGroup G.carrier] in
private theorem exp_derivative (c : ExpChart G.carrier G.model)
    (hd : ∀ X, chartD G.model G.model c.exp 0 X = X)
    (hol : MDifferentiable 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) c.exp) :
    HasFDerivAt (chartAt G.model (1 : G.carrier) ∘ c.exp)
      (ContinuousLinearMap.id ℝ G.model) 0 := by
  let e := chartAt G.model (1 : G.carrier)
  have h₀ : c.exp 0 ∈ e.source := by rw [c.exp_zero]; exact mem_chart_source _ _
  have he : DifferentiableAt ℂ (e ∘ c.exp) 0 :=
    mdifferentiableAt_iff_differentiableAt.mp
      (((mdifferentiable_chart (I := 𝓘(ℂ,G.model)) (1 : G.carrier)).mdifferentiableAt
        h₀).comp 0 (hol 0))
  have hh : fderiv ℂ (e ∘ c.exp) 0 = ContinuousLinearMap.id ℂ G.model := by
    ext X
    have hd' := hd X
    rw [chartD,mfderiv,ite_eq_left (hol 0)] at hd'
    change fderivWithin ℂ (chartAt G.model (c.exp 0) ∘ c.exp)
      (range (id : G.model → G.model)) 0 X = X at hd'
    rw [c.exp_zero, Set.range_id, fderivWithin_univ] at hd'
    exact hd'
  have h := he.hasFDerivAt.restrictScalars ℝ
  rw [hh] at h
  exact h

/-- Exponential coordinates adapted to a compact subgroup induce a Lie group
    atlas for the original topology. In its identity chart, the differential of
    the inclusion is the given inclusion of real tangent spaces. -/
theorem polarizedRealSubgroup (c : ExpChart G.carrier G.model) (K : Subgroup G.carrier)
    (hK : IsCompact (K : Set G.carrier)) (hd : ∀ X, chartD G.model G.model c.exp 0 X = X)
    (hol : MDifferentiable 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) c.exp)
    (di : ∀ᶠ y in 𝓝 (1 : G.carrier), MDifferentiableAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) c.exp.symm y)
    (hnear : ∀ᶠ X in 𝓝 (0 : G.model), c.exp X ∈ K ↔ X ∈ compactLie c K hK) :
    let D := compactLie c K hK
    ∃ a : ChartedSpace D K, letI := a
    ∃ b : LieGroup 𝓘(ℝ,D) ∞ K, letI := b
    ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,G.model) ∞ K.subtype ∧
    ∀ v : D, NzLean.Algebra.RealFormDifferentialExtension.differential D G.model
      K.subtype v = (v : G.model) := by
  let : FiniteDimensional ℝ G.model := FiniteDimensional.trans ℝ ℂ _
  let : IsManifold 𝓘(ℝ,G.model) ∞ G.carrier := Submersion.underlyingRealManifold
  let : ContMDiffMul 𝓘(ℝ,G.model) ∞ G.carrier := by
    constructor
    intro x
    have hm := contMDiff_mul 𝓘(ℂ,G.model) ∞ x
    rw [contMDiffAt_iff] at hm ⊢
    exact ⟨hm.1,hm.2.restrict_scalars ℝ⟩
  let : LieGroup 𝓘(ℝ,G.model) ∞ G.carrier := by
    constructor
    intro g
    have hi := contMDiff_inv 𝓘(ℂ,G.model) ∞ g
    rw [contMDiffAt_iff] at hi ⊢
    exact ⟨hi.1,hi.2.restrict_scalars ℝ⟩
  let D := compactLie c K hK
  have ht : Tendsto c.exp (𝓝 0) (𝓝 1) := by
    simpa only [c.exp_zero] using hol.continuous.tendsto 0
  obtain ⟨V,hV,oV,hV1⟩ := mem_nhds_iff.mp di
  obtain ⟨U,hsub,hU,h0⟩ := mem_nhds_iff.mp (hnear.and (ht.eventually (oV.mem_nhds hV1)))
  let e := c.exp.restrOpen U hU
  obtain ⟨p,hp⟩ := LinearMap.exists_leftInverse_of_injective D.subtype
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hs (y) (hy : y ∈ e.target) := hsub (show e.symm y ∈ U from (e.map_target hy).2)
  have hback (y) (hy : y ∈ e.target) (hk : y ∈ K) : e.symm y ∈ D := by
    apply (hs y hy).1.mp
    change e (e.symm y) ∈ K
    rw [e.right_inv hy]
    exact hk
  have hinv (y) (hy : y ∈ e.target) : ContMDiffAt 𝓘(ℝ,G.model) 𝓘(ℝ,G.model) ∞ e.symm y := by
    apply inverse_smooth (G := G)
    have h := (hs y hy).2
    change e (e.symm y) ∈ V at h
    rw [e.right_inv hy] at h
    filter_upwards [oV.mem_nhds h] with z hz
    exact hV hz
  let B : RealSlice K D := {
    e := e
    zero := ⟨c.zero_mem,h0⟩
    one := c.exp_zero
    inside := fun v => (expIn c K hK v).property
    back := hback
    proj := p.toContinuousLinearMap
    retract := fun v => LinearMap.congr_fun hp v
    smooth := fun v _ => Submersion.smoothAt_of_holomorphicCoordinate
      isOpen_univ (fun z _ => hol z) v (mem_univ _)
    smoothInv := hinv }
  exact ⟨B.charts,B.lie,B.inclusion,B.derivative (exp_derivative (G := G) c hd hol)⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
