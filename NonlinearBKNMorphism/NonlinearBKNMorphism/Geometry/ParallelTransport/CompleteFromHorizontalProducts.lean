import NonlinearBKNMorphism.Geometry.FlatBundles.CompleteBundleCategory

/-! # Smooth completeness of genuine horizontal products -/

noncomputable section
set_option quotPrecheck false

open Set Filter Topology CategoryTheory
open scoped Manifold Topology unitInterval ContDiff

namespace NonlinearHodge.PaperGeometry.FlatCharts.HorizontalProducts

universe u
variable {X B Y : ComplexManifold.{u}} {f : X.carrier → B.carrier} {ι : Type u}
  {s : ∀ x, TangentSequence.HorizontalLift (E := X.model) (B := B.model) f x}
  (A : HorizontalProducts X B Y f s ι)

local instance : NormedSpace ℝ X.model := NormedSpace.restrictScalars ℝ ℂ X.model
local instance : NormedSpace ℝ B.model := NormedSpace.restrictScalars ℝ ℂ B.model
local instance (b : B.carrier) : FiniteDimensional ℂ (TangentSpace 𝓘(ℂ,B.model) b) :=
  inferInstanceAs (FiniteDimensional ℂ B.model)

local notation "IX" => 𝓘(ℂ,X.model)
local notation "IB" => 𝓘(ℂ,B.model)
local notation "IRX" => 𝓘(ℝ,X.model)
local notation "IRB" => 𝓘(ℝ,B.model)
local notation "IY" => 𝓘(ℂ,Y.model)
local notation "IP" => ModelWithCorners.prod IB IY

include A in
/-- A smooth base path lifts to the original total space by continuation
in the covering of horizontal plaques. Its derivative is the prescribed
horizontal lift, also at the two endpoints. -/
theorem smoothComplete : PlaqueAtlas.SmoothComplete s := by
  classical
  intro γ smooth x hx
  let ψ : C(I,B.carrier) := ⟨fun r => γ r.val,
    continuousOn_iff_continuous_domRestrict.mp (fun t ht => (smooth t ht).continuousAt.continuousWithinAt)⟩
  let P := horizontalCore A.core A.flat
  let H := horizontal_isCoveringMap A.core A.flat
  let a := (originalPoints A.core A.flat).symm (A.originalEquiv.symm x)
  have hstart : ψ 0 = P.proj a := hx.symm
  let l : C(I,P.TotalSpace) := H.liftPath ψ a hstart
  have base (r : I) : (l r).1 = γ r.val :=
    congrFun (H.liftPath_lifts ψ a hstart) r
  let Φ := A.originalEquiv ∘ originalPoints A.core A.flat
  let c (t : ℝ) : X.carrier := if ht : t ∈ unitInterval then Φ (l ⟨t,ht⟩) else x
  have c_eq (t : ℝ) (ht : t ∈ unitInterval) : c t = Φ (l ⟨t,ht⟩) := dite_eq_left ht
  have over (t : ℝ) (ht : t ∈ unitInterval) : f (c t) = γ t := by
    rw [c_eq t ht]
    change f (A.originalEquiv (originalPoints A.core A.flat (l ⟨t,ht⟩))) = _
    rw [A.originalEquiv_proj]
    exact base ⟨t,ht⟩
  have init : c 0 = x := by
    rw [c_eq 0 unitInterval.zero_mem]
    change Φ (l (0 : I)) = x
    rw [show l (0 : I) = a from H.liftPath_zero ψ a hstart]
    simp [Φ,a]
  refine ⟨c,init,?_⟩
  intro t ht
  refine ⟨over t ht,?_⟩
  let b := γ t
  let i := A.indexAt b
  let e := A.chart i
  let z := l ⟨t,ht⟩
  let y := ((P.localTriv i) z).2.point
  let q (r : B.carrier) := e.toOpenPartialHomeomorph.symm (r,y)
  have hb : b ∈ e.baseSet := A.covers b
  have hz : z ∈ (P.localTriv i).source := (P.localTriv i).mem_source.mpr
    (show z.1 ∈ e.baseSet from (base ⟨t,ht⟩).symm ▸ hb)
  have hn : ∀ᶠ r : I in 𝓝 (⟨t,ht⟩ : I),
      (l r) ∈ (P.localTriv i).source ∧ ((P.localTriv i) (l r)).2 = ((P.localTriv i) z).2 := by
    have cont := ((P.localTriv i).toOpenPartialHomeomorph.continuousAt hz).comp
      l.continuous.continuousAt
    have src : ∀ᶠ r : I in 𝓝 (⟨t,ht⟩ : I), l r ∈ (P.localTriv i).source :=
      l.continuous.continuousAt ((P.localTriv i).open_source.mem_nhds hz)
    have fiber : ∀ᶠ r : I in 𝓝 (⟨t,ht⟩ : I), ((P.localTriv i) (l r)).2 = ((P.localTriv i) z).2 :=
      cont.snd (isOpen_discrete _ |>.mem_nhds (mem_singleton _))
    exact src.and fiber
  have on_chart (r : I) (hr : l r ∈ (P.localTriv i).source)
      (eq : ((P.localTriv i) (l r)).2 = ((P.localTriv i) z).2) : Φ (l r) = q (γ r.val) := by
    have hbase : γ r.val ∈ e.baseSet := base r ▸ (P.localTriv i).mem_source.mp hr
    have Hc := A.originalEquiv_in_chart (originalPoints A.core A.flat (l r)) i
      (show (originalPoints A.core A.flat (l r)).1 ∈ e.baseSet from (base r).symm ▸ hbase)
    have first : (e (Φ (l r))).1 = γ r.val := by
      have hx : f (Φ (l r)) = γ r.val :=
        (A.originalEquiv_proj _).trans (base r)
      exact (e.proj_toFun _ (e.mem_source.mpr (hx.symm ▸ hbase))).trans hx
    have second : (e (Φ (l r))).2 = y := by
      change (A.chart i (A.originalEquiv (originalPoints A.core A.flat (l r)))).2 = _
      rw [Hc]
      exact congrArg Plaque.point eq
    have hs : Φ (l r) ∈ e.source := e.mem_source.mpr
      ((A.originalEquiv_proj _).symm ▸ (base r).symm ▸ hbase)
    have eq' : e (Φ (l r)) = (γ r.val,y) := Prod.ext first second
    exact (e.toOpenPartialHomeomorph.left_inv hs).symm.trans
      (congrArg e.toOpenPartialHomeomorph.symm eq')
  have ct : c t = q b := (c_eq t ht).trans (on_chart ⟨t,ht⟩ hz rfl)
  have near : c =ᶠ[𝓝[unitInterval] t] q ∘ γ := by
    apply (eventually_nhds_subtype_iff unitInterval ⟨t,ht⟩ _).mp
    filter_upwards [hn] with r hr
    exact (c_eq r.val r.property).trans (on_chart r hr.1 hr.2)
  have dq : MDifferentiableAt IB IX q b := A.plaque_diff i hb y
  have qr : HasMFDerivAt IRB IRX q b ((mfderiv IB IX q b).restrictScalars ℝ) :=
    ⟨dq.continuousAt,dq.hasMFDerivAt.2.restrictScalars ℝ⟩
  have dγ := ((smooth t ht).mdifferentiableAt (by simp)).hasMFDerivAt
  have d := (qr.comp t dγ).hasMFDerivWithinAt.congr_of_eventuallyEq near ct
  apply d.congr_mfderiv
  apply ContinuousLinearMap.ext
  intro v
  let w := mfderiv 𝓘(ℝ,ℝ) IRB γ t v
  change mfderiv IB IX q b w = (s (c t)).val w
  rw [ct]
  exact A.horizontal i b hb y w


/-- The fiber coordinate of any product chart is a first integral of the
given splitting. Its submersivity and kernel follow from the chart derivative. -/
def productFirstIntegral (x : X.carrier) : FirstIntegral s Y x := by
  let i := A.indexAt (f x)
  let e := (A.chart i).toOpenPartialHomeomorph
  have hx : x ∈ e.source := (A.chart i).mem_source.mpr (A.covers (f x))
  let h : e.MDifferentiable IX IP :=
    ⟨fun z hz => (A.forward i z hz).mdifferentiableWithinAt,
      fun z hz => (A.inverse i z hz).mdifferentiableWithinAt⟩
  have snd (z : X.carrier) (hz : z ∈ e.source) (v : X.model) :
      ((h.mfderiv hz) v).2 =
        mfderiv IX IY (fun p => (e p).2) z v := by
    have hd : MDifferentiableAt IP IY (Prod.snd : B.carrier × Y.carrier → Y.carrier) (e z) :=
      mdifferentiableAt_snd
    change _ = mfderiv IX IY (Prod.snd ∘ e) z v
    rw [mfderiv_comp z hd (h.mdifferentiableAt hz),mfderiv_snd]
    rfl
  refine ⟨e.source,e.open_source,hx,fun p => (e p).2,?_ ,?_ ,?_⟩
  · intro z hz
    exact mdifferentiableAt_snd.comp z (h.mdifferentiableAt hz)
  · intro z hz
    have fst (v : X.model) : ((h.mfderiv hz) v).1 =
        TangentSequence.projection (E := X.model) (B := B.model) f z v := by
      have germ : Prod.fst ∘ e =ᶠ[𝓝 z] f :=
        (A.chart i).coe_fst_eventuallyEq_proj hz
      have eq : mfderiv IX IB (Prod.fst ∘ e) z = mfderiv IX IB f z := germ.mfderiv_eq
      rw [mfderiv_comp z mdifferentiableAt_fst (h.mdifferentiableAt hz),mfderiv_fst] at eq
      exact congrArg (fun m : X.model →L[ℂ] B.model => m v) eq
    have kill (v : B.model) :
        mfderiv IX IY (fun p => (e p).2) z ((s z).val v) = 0 :=
      A.label_kills_horizontal i ((A.chart i).mem_source.mp hz) v
    ext v
    constructor
    · intro hv
      have hv0 := LinearMap.mem_ker.mp hv
      let w := TangentSequence.projection (E := X.model) (B := B.model) f z v
      refine LinearMap.mem_range.mpr ⟨w,?_⟩
      apply (h.mfderiv hz).injective
      apply Prod.ext
      · exact (fst ((s z).val w)).trans (((s z).property w).trans (fst v).symm)
      · exact ((snd z hz ((s z).val w)).trans (kill w)).trans
          (hv0.symm.trans (snd z hz v).symm)
    · rintro ⟨w,rfl⟩
      exact LinearMap.mem_ker.mpr (kill w)
  · intro w
    refine ⟨(h.mfderiv hx).symm (0,w),?_⟩
    exact (snd x hx _).symm.trans
      (congrArg Prod.snd ((h.mfderiv hx).apply_symm_apply (0,w)))

/-- Whole-fiber horizontal charts produce a complete bundle in the
differential category. -/
def toCompleteBundle (hf : MDifferentiable IX IB f) : CompleteBundle B where
  total := X
  fiber := Y
  transverse := Y
  projection := ⟨f,hf⟩
  lift := s
  firstIntegral := A.productFirstIntegral
  trivialization b := A.chart (A.indexAt b)
  covers := A.covers
  forward b := A.forward (A.indexAt b)
  inverse b := A.inverse (A.indexAt b)
  complete := A.smoothComplete
end NonlinearHodge.PaperGeometry.FlatCharts.HorizontalProducts
