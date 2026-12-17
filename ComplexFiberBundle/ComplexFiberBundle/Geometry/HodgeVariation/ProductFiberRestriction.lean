import ComplexFiberBundle.Geometry.HodgeVariation.ClassifyingOrbitDerivative
import ComplexFiberBundle.Geometry.HodgeVariation.FixedFrameTensors

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
open BundleTypes
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6


variable {B E Z ι : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {K : ι → B × E → B →L[ℝ] E} {J : ι → B × E → E →L[ℝ] E}
    {Φ : ι → B × E → E →L[ℝ] Z} {i : ι} {b : B} {x : E}

/-- Restriction of a submersion chart to a single fiber intertwines
the complex structures and pulls back the local relative form. -/
theorem fiberJacobian (C : AdaptedChart (ℂ × Z) K J Φ i (b,x)) :
    let d := fun y => (C.chart (b,y)).2
    DifferentiableAt ℝ d x ∧ ∀ w,
      fderiv ℝ d x (J i (b,x) w) = Complex.I • fderiv ℝ d x w ∧
      Φ i (b,x) w = C.a (C.chart (b,x)) (fderiv ℝ d x w) := by
  intro d
  have h : DifferentiableAt ℝ C.chart (b,x) :=
    (C.smooth.contDiffAt (C.chart.open_source.mem_nhds C.mem)).differentiableAt (by simp)
  have hi : HasFDerivAt (fun y : E => (b,y))
      ((0 : E →L[ℝ] B).prod (ContinuousLinearMap.id ℝ E)) x :=
    (hasFDerivAt_const b x).prodMk (hasFDerivAt_id x)
  have hd := (h.hasFDerivAt.comp (f := fun y : E => (b,y)) x hi).snd
  have he (w : E) : fderiv ℝ d x w = (fderiv ℝ C.chart (b,x) (0,w)).2 := by
    rw [show fderiv ℝ d x = _ from hd.fderiv]
    rfl
  refine ⟨hd.differentiableAt,fun w => ⟨?_,?_⟩⟩
  · rw [he,he]
    simpa only [total,map_zero,smul_zero,zero_add,Prod.smul_snd] using
      congrArg Prod.snd (C.complexStructure _ C.mem (0,w))
  · rw [he]
    exact C.relativeForm _ C.mem w

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
end

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
open BundleTypes
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {S G E Z κ η ι : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {T : Parameter} {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} {e : η}
    {V : T.Pts → Type*} [∀ t, TopologicalSpace (V t)] {t₀ : T.Pts}
    {A : ∀ t, Atlas (V t) E S G ι}

variable {α F : Type*} {c : T.Pts → α → OpenPartialHomeomorph S ℂ}
    {fr : Marked.Frames T V α Z} {u : T.Pts → FixedTensor ι E Z}
    [IsTopologicalGroup G] [FiniteDimensional ℂ Z]
open Marked

variable [NormedAddCommGroup F] [NormedSpace ℂ F]

namespace FrameSelection

variable (X : FrameSelection T A D H c fr t₀)
    (hg : ComplexSemisimple H e)
    (hf : Marked.familyIn (D := T) (X := fun _ => S) A c H u fr)
    (hp : ∀ t, fixedPair (A t) H e F (u t)) (hc : Marking T D c) (hs : CurveHol T c)

def transport (t : T.Pts) (ht : t ∈ X.Y.R.N) (l j : ι) : E → E :=
  (A t).c j ∘ (X.Y.R.f t ht) ∘ ((A t₀).c l).symm

def Identifies (J : ι → Coord T.dim × E → E →L[ℝ] E)
    (Φ : ι → Coord T.dim × E → E →L[ℝ] Z) (u : T.Pts → FixedTensor ι E Z) : Prop :=
  ∀ (t : T.Pts) (ht : t ∈ X.Y.R.N) (l j : ι) (x : E), x ∈ ((A t₀).c l).target →
    X.Y.R.f t ht (((A t₀).c l).symm x) ∈ ((A t).c j).source →
    let f := X.transport t ht l j
    DifferentiableAt ℝ f x ∧ ∀ w : E,
      fderiv ℝ f x (J l (t.val,x) w) = (u t).J j (f x) (fderiv ℝ f x w) ∧
      (u t).Φ j (f x) (fderiv ℝ f x w) = Φ l (t.val,x) w

omit [IsTopologicalGroup G] [FiniteDimensional ℂ Z] [Group G] in
private theorem slice_germ (hf : Marked.familyIn (D := T) (X := fun _ => S) A c H u fr)
    (t : T.Pts) (i : α) (v : Loc T) (z : ℂ)
    (hz : (z,t) ∈ fr.domain i v) :
    FrameGerm (A t) (c t i) (u t) (fr.lift i v t) z (fr.coeff i v (z,t)) := by
  refine ⟨(hf.2.1 i v (z,t) hz).1,?_⟩
  have h : ContinuousAt (fun y : ℂ => (y,t)) z := continuousAt_id.prodMk_nhds continuousAt_const
  filter_upwards [h.eventually ((hf.1 i v).1.eventually_mem hz)] with y hy
  exact (hf.2.1 i v (y,t) hy).1.2.1

/-- The original marked fiber and its complex frame expression coincide
at all points of the product chart, in every target coordinate. -/
theorem slice_frame {t : T.Pts} (ht : t ∈ X.Y.R.N)
    {r i : S} {l : ι} {k : η} {x : E}
    (hx : (t.val,x) ∈ (X.chart hg r i l k).source) :
    let z := (X.chart hg r i l k (t.val,x)).2
    z.2 ∈ (H.c k).target ∧ (z.1,t) ∈ fr.domain (X.J i) (X.z i) ∧
    X.Y.R.f t ht (((A t₀).c l).symm x) =
      (A t).R ((H.c k).symm z.2) (fr.lift (X.J i) (X.z i) t z.1) := by
  intro z
  obtain ⟨_,_,hk,t',_,he,_,_,hd,hv⟩ := X.coordinate hg r i l k (t.val,x) hx
  have he' : t' = t := Subtype.ext he
  subst t'
  exact ⟨hk,hd,hv⟩

/-- Each slice tensor obtained from the total charts is the pullback
of the prescribed tensor by the actual smooth bundle identification. -/
theorem identifies :
    let R := X.coordinates hg hf hp hc hs
    X.Identifies R.J R.Φ u := by
  intro R t ht l j x hx hj f
  have hb : t.val ∈ X.Y.U := ⟨t,ht,rfl⟩
  obtain ⟨r,i,k,hq⟩ := (X.smoothAtlas hg).2.2.1 l (t.val,x) ⟨hb,hx⟩
  let C := X.patch hg hf r i l k
  have hi : C ∈ R.charts l := ⟨r,i,k,rfl⟩
  let d := fun y : E => (X.chart hg r i l k (t.val,y)).2
  let σ := fr.lift (X.J i) (X.z i) t
  let a := fr.coeff (X.J i) (X.z i) ((d x).1,t)
  let g := (H.c k).symm (d x).2
  let L := frameMap (A t) H j k σ
  obtain ⟨hk,hd,hv⟩ := X.slice_frame hg ht (r := r) (i := i) (l := l) (k := k) hq
  have hg' : g ∈ (H.c k).source := (H.c k).map_target hk
  have hj' : (A t).R g (σ (d x).1) ∈ ((A t).c j).source := hv ▸ hj
  have hf' : FrameGerm (A t) (c t (X.J i)) (u t) σ (d x).1 a :=
    slice_germ hf t _ _ _ hd
  have hF : DifferentiableAt ℝ L (d x) ∧ ∀ w,
      fderiv ℝ L (d x) (Complex.I • w) = (u t).J j (f x) (fderiv ℝ L (d x) w) ∧
      (u t).Φ j (f x) (fderiv ℝ L (d x) w) = w.1 • adjointAt H e g⁻¹ a := by
    have he := frameMap_tensors (X.Y.pr t) hg (hp t) hf' hg' hj'
    have hy : H.c k g = (d x).2 := (H.c k).right_inv hk
    have hval : f x = (A t).c j ((A t).R g (σ (d x).1)) := congrArg ((A t).c j) hv
    dsimp only at he
    rw [hy] at he
    rw [hval]
    exact he
  have hsame : f =ᶠ[𝓝 x] L ∘ d := by
    have ht' : ContinuousAt (fun y : E => (t.val,y)) x :=
      continuousAt_const.prodMk_nhds continuousAt_id
    filter_upwards [ht'.eventually ((X.chart hg r i l k).open_source.eventually_mem hq)]
      with y hy
    exact congrArg ((A t).c j) (X.slice_frame hg ht (r := r) (i := i)
      (l := l) (k := k) hy).2.2
  have hD : DifferentiableAt ℝ d x ∧ ∀ w,
      fderiv ℝ d x (R.J l (t.val,x) w) = Complex.I • fderiv ℝ d x w ∧
      R.Φ l (t.val,x) w =
        relativeForm H e k (X.coeff i) (X.chart hg r i l k (t.val,x)) (fderiv ℝ d x w) :=
    fiberJacobian (R.adapted hi (p := (t.val,x)) hq)
  have hT := (hF.1.hasFDerivAt.comp (f := d) x hD.1.hasFDerivAt).congr_of_eventuallyEq hsame
  refine ⟨hT.differentiableAt,fun w => ?_⟩
  rw [hT.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,(hD.2 w).1]
  refine ⟨(hF.2 _).1,?_⟩
  rw [(hF.2 _).2,(hD.2 w).2,relativeForm_apply]
  have hfirst := (X.coordinate hg r i l k (t.val,x) hq).2.1
  dsimp only [coeff]
  rw [hfirst,ret_val]

end FrameSelection
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
end
