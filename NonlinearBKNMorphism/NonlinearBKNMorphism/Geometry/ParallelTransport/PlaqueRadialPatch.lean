import NonlinearBKNMorphism.Geometry.ParallelTransport.PlaqueProduct
import Mathlib.Analysis.Convex.Contractible

/-! # Radial neighborhoods and the center fiber of a holomorphic bundle -/

noncomputable section
open Set Filter Topology
open scoped Manifold Topology unitInterval

namespace NonlinearHodge.PaperGeometry.FlatCharts.PlaqueAtlas

universe u
variable {X B Y : ComplexManifold.{u}} {f : X.carrier → B.carrier}

def CenterFiber.ofTrivialization {s : B.carrier} (d : Bundle.Trivialization Y.carrier f)
    (hs : s ∈ d.baseSet)
    (forward : ∀ x ∈ d.source, MDifferentiableAt 𝓘(ℂ,X.model)
      (𝓘(ℂ,B.model).prod 𝓘(ℂ,Y.model)) d x)
    (inverse : ∀ q ∈ d.target, MDifferentiableAt (𝓘(ℂ,B.model).prod 𝓘(ℂ,Y.model))
      𝓘(ℂ,X.model) d.toOpenPartialHomeomorph.symm q) :
    CenterFiber X B Y f s where
  atCenter y := d.toOpenPartialHomeomorph.symm (s,y)
  label x := (d x).2
  over _ := d.proj_symm_apply' hs
  left _ := congrArg Prod.snd (d.apply_symm_apply' hs)
  right x eq := by
    have src : x ∈ d.source := d.mem_source.2 (eq.symm ▸ hs)
    rw [← eq]
    exact d.symm_apply_mk_proj src
  holLift y := (inverse (s,y) (d.mem_target.2 hs)).comp y
    (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  holLabel x eq := by
    have hg : MDifferentiableAt (𝓘(ℂ,B.model).prod 𝓘(ℂ,Y.model)) 𝓘(ℂ,Y.model)
        Prod.snd (d x) := mdifferentiableAt_snd
    exact hg.comp x (forward x (d.mem_source.2 (eq.symm ▸ hs)))

/-- A chart ball contained in the target of the preferred chart yields a
radial patch. Outside its source the arbitrary extension is constant. -/
def RadialPatch.ofBall (s : B.carrier) {r : ℝ} (hr : 0 < r)
    (inside : Metric.ball (chartAt B.model s s) r ⊆ (chartAt B.model s).target) :
    RadialPatch B := by
  classical
  letI := NormedSpace.restrictScalars ℝ ℂ B.model
  let e := chartAt B.model s
  let W := Metric.ball (e s) r
  let U := e.source ∩ e ⁻¹' W
  have hU : IsOpen U := e.isOpen_inter_preimage Metric.isOpen_ball
  have hs : s ∈ U := ⟨mem_chart_source _ _,Metric.mem_ball_self hr⟩
  have imageU : e '' U = W := by
    ext q
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx.2
    · intro hq
      exact ⟨e.symm q,⟨e.map_target (inside hq),by simpa [e.right_inv (inside hq)] using hq⟩,
        e.right_inv (inside hq)⟩
  letI : ContractibleSpace W := (convex_ball (e s) r).contractibleSpace ⟨e s,hs.2⟩
  letI : ContractibleSpace U :=
    (e.homeomorphOfImageSubsetSource (s := U) inter_subset_left imageU).contractibleSpace
  letI : LocallyPathConnectedSpace B.carrier := ChartedSpace.locallyPathConnectedSpace B.model B.carrier
  letI : LocallyPathConnectedSpace U := hU.locallyPathConnectedSpace
  let a (t : I) (q : B.model) : B.model := e s + (t : ℝ) • (q - e s)
  have ha {t : I} {q : B.model} (hq : q ∈ W) : a t q ∈ W := by
    have cv := (convex_ball (e s) r) hs.2 hq (unitInterval.one_sub_nonneg t) (unitInterval.nonneg t)
      (show 1 - (t : ℝ) + (t : ℝ) = 1 by ring)
    convert cv using 1
    simp only [a,sub_smul,smul_sub,one_smul]
    abel
  have ha0 (q : B.model) : a 0 q = e s := by simp [a]
  have ha1 (q : B.model) : a 1 q = q := by simp [a]
  let g (p : I × B.carrier) := e.symm (a p.1 (e p.2))
  let h (p : I × B.carrier) := if p.2 ∈ U then g p else s
  have hg (b : B.carrier) (hb : b ∈ U) (t : I) : ContinuousAt g (t,b) := by
    have d : ContinuousAt (fun p : I × B.carrier => a p.1 (e p.2)) (t,b) := by
      have h1 := continuous_subtype_val.continuousAt (x := t)
      have h2 : ContinuousAt (fun p : I × B.carrier => e p.2) (t,b) :=
        (e.continuousAt hb.1).comp continuous_snd.continuousAt
      exact continuousAt_const.add ((h1.comp continuous_fst.continuousAt).smul
        (h2.sub continuousAt_const))
    have hinv := e.continuousOn_invFun.continuousAt (e.open_target.mem_nhds (inside (ha (t := t) hb.2)))
    exact ContinuousAt.comp (f := fun p : I × B.carrier => a p.1 (e p.2)) hinv d
  have gue (b : B.carrier) (hb : b ∈ U) (t : I) : g =ᶠ[𝓝 (t,b)] h := by
    filter_upwards [continuous_snd.continuousAt (hU.mem_nhds hb)] with p hp
    change p.2 ∈ U at hp
    simp [h,hp]
  let line (p : I × (U × U)) := e p.2.1.val + (p.1 : ℝ) • (e p.2.2.val - e p.2.1.val)
  have lineW (p : I × (U × U)) : line p ∈ W := by
    let x := e p.2.1.val
    let y := e p.2.2.val
    have cv := (convex_ball (e s) r) p.2.1.property.2 p.2.2.property.2
      (unitInterval.one_sub_nonneg p.1) (unitInterval.nonneg p.1)
      (show 1 - (p.1 : ℝ) + (p.1 : ℝ) = 1 by ring)
    convert cv using 1
    simp only [line,sub_smul,smul_sub,one_smul]
    abel
  have e_cont : Continuous (fun b : U => e b.val) :=
    (e.continuousOn.mono inter_subset_left).domRestrict
  have line_cont : Continuous line := by
    have d₁ : Continuous (fun p : I × (U × U) => e p.2.1.val) :=
      e_cont.comp (continuous_fst.comp continuous_snd)
    have d₂ : Continuous (fun p : I × (U × U) => e p.2.2.val) :=
      e_cont.comp (continuous_snd.comp continuous_snd)
    exact d₁.add ((continuous_subtype_val.comp continuous_fst).smul (d₂.sub d₁))
  have decoded (p : I × (U × U)) : e.symm (line p) ∈ U := by
    have ht := inside (lineW p)
    refine ⟨e.map_target ht,?_⟩
    change e (e.symm (line p)) ∈ W
    rw [e.right_inv ht]
    exact lineW p
  let seg : C(I × (U × U),U) := ⟨_,(e.continuousOn_invFun.comp_continuous line_cont
    (fun p => inside (lineW p))).subtype_mk decoded⟩
  refine { baseSet := U
           open_baseSet := hU
           center := s
           center_mem := hs
           radial := h
           time := ?_
           joint := fun b hb t => (hg b hb t).congr (gue b hb t)
           hol := ?_
           start := ?_
           finish := ?_
           stays := ?_
           outside := fun b hb _ => if_neg hb
           segment := seg
           segment_start := ?_
           segment_finish := ?_
           segment_reverse := ?_
           segment_refl := ?_
           segment_radial := ?_ }
  · intro b
    by_cases hb : b ∈ U
    · rw [show (fun t => h (t,b)) = fun t => g (t,b) from funext fun _ => if_pos hb]
      apply continuous_iff_continuousAt.mpr
      intro t
      have he : ContinuousAt (fun u : I => (u,b)) t := continuous_id.continuousAt.prodMk continuous_const.continuousAt
      exact ContinuousAt.comp (f := fun u : I => (u,b)) (hg b hb t) he
    · simpa [h,hb] using (continuous_const : Continuous (fun _ : I => s))
  · intro b hb t
    have da : MDifferentiableAt 𝓘(ℂ,B.model) 𝓘(ℂ,B.model) (a t) (e b) := by
      apply mdifferentiableAt_iff_differentiableAt.mpr
      have dsub : DifferentiableAt ℂ (fun q : B.model => q - e s) (e b) :=
        differentiableAt_id.sub_const _
      have da' := dsub.const_smul ((t : ℝ) : ℂ)
      have dc : DifferentiableAt ℂ (fun _ : B.model => e s) (e b) := differentiableAt_const _
      exact dc.add da'
    have de : MDifferentiableAt 𝓘(ℂ,B.model) 𝓘(ℂ,B.model) e b :=
      (mdifferentiable_chart s).mdifferentiableAt hb.1
    have di : MDifferentiableAt 𝓘(ℂ,B.model) 𝓘(ℂ,B.model) e.symm (a t (e b)) :=
      (mdifferentiable_chart s).mdifferentiableAt_symm (inside (ha hb.2))
    refine ((di.comp (e b) da).comp b de).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hb] with z hz
    exact if_pos hz
  · intro b
    by_cases hb : b ∈ U
    · simp [h,g,hb,ha0,e.left_inv hs.1]
    · simp [h,hb]
  · intro b hb
    simp [h,g,hb,ha1,e.left_inv hb.1]
  · intro b hb t
    have target := inside (ha (t := t) hb.2)
    rw [show h (t,b) = e.symm (a t (e b)) from if_pos hb]
    exact ⟨e.map_target target,by
      change e (e.symm (a t (e b))) ∈ W
      rw [e.right_inv target]
      exact ha hb.2⟩

  · intro x y
    apply Subtype.ext
    change e.symm (line (0,(x,y))) = x.val
    simp [line,e.left_inv x.property.1]
  · intro x y
    apply Subtype.ext
    change e.symm (line (1,(x,y))) = y.val
    simp [line,e.left_inv y.property.1]
  · intro x y t
    apply Subtype.ext
    change e.symm (line (unitInterval.symm t,(y,x))) = e.symm (line (t,(x,y)))
    apply congrArg e.symm
    simp only [line,unitInterval.coe_symm_eq,sub_smul,smul_sub,one_smul]
    abel
  · intro x t
    apply Subtype.ext
    change e.symm (line (t,(x,x))) = x.val
    simp [line,e.left_inv x.property.1]
  · intro b t
    change e.symm (line (t,(⟨s,hs⟩,b))) = h (t,b.val)
    exact (if_pos b.property).symm

end NonlinearHodge.PaperGeometry.FlatCharts.PlaqueAtlas
