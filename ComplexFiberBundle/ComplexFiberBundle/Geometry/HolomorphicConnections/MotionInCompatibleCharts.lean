import ComplexFiberBundle.Geometry.HolomorphicConnections.IntrinsicCompactConverse
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section
open Filter Set
open scoped Topology ContDiff Manifold BigOperators Classical
open NzLean.HolomorphicConnections.RealBundleTransport
open ComplexFiberBundle.Geometry.ParallelTransport
open ComplexFiberBundle.Geometry.ParallelTransport.Intrinsic
namespace ComplexFiberBundle.Geometry.HolomorphicConnections
open FiniteTangent.ProductCharts
open FiniteTangent.ProductCharts.ProjectionAtlas (ModelProduct Isotrivial)
open IntrinsicPair

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u
variable {n m : ℕ}

variable {X S Y : Type u}
  [TopologicalSpace X] [T2Space X] [ChartedSpace (TotalModel n m) X]
  [IsManifold 𝓘(ℝ,TotalModel n m) ∞ X]
  [TopologicalSpace S] [T2Space S] [ChartedSpace (Coord n) S]
  [IsManifold 𝓘(ℂ,Coord n) 1 S]
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace (Coord m) Y]
  [IsManifold 𝓘(ℝ,Coord m) ∞ Y]
  {f : X → S}
variable {P : ComplexBundle n m Y f}


variable {b : S}

/-- The smooth coordinates of the vertical tangent are read using P.chart.
The common reference fiber carries the given complex structure of P,
independently of the arbitrary real smooth charts on Y. -/
structure CompatibleChart (P : ComplexBundle n m Y f) (b : S) where
  B : LocalRadial.CoordinateBall n S
  T : OpenPartialHomeomorph (Coord n × FiberAt f b) X
  isProduct : ModelProduct P b B T

namespace CompatibleChart
variable (L : CompatibleChart P b)

abbrev U := L.B.chart.source
abbrev β := L.B.chart


def move (i : S × Y) (p : Coord n × TotalModel n m) : TotalModel n m :=
  P.chart i (L.T (L.β ((chartAt (Coord n) i.1).symm p.1),(L.T.symm ((P.chart i).symm p.2)).2))

def lift (i : S × Y) (z : TotalModel n m) : Mat n m :=
  (fderiv ℝ (L.move i) (z.1,z)).comp (ContinuousLinearMap.inl ℝ _ _)

lemma tmem {x : X} (h : f x ∈ L.U) : x ∈ L.T.target := by
  rw [L.isProduct.2.1]
  exact h

lemma baseMem (P : ComplexBundle n m Y f) {i : S × Y} {x : X}
    (h : x ∈ (P.chart i).source) : f x ∈ (chartAt (Coord n) i.1).source :=
  P.patch_in i.1 ((P.chart_source _ _).mp h).1

lemma coeffBase (P : ComplexBundle n m Y f) {i : S × Y} {x : X}
    (h : x ∈ (P.chart i).source) : (P.chart i x).1 = chartAt (Coord n) i.1 (f x) :=
  congrArg Prod.fst (P.chart_eq _ _ h)

lemma liftBack (P : ComplexBundle n m Y f) {i : S × Y} {z : TotalModel n m}
    (h : z ∈ (P.chart i).target) : (chartAt (Coord n) i.1).symm z.1 = f ((P.chart i).symm z) := by
  have hc := coeffBase P ((P.chart i).map_target h)
  rw [(P.chart i).right_inv h] at hc
  rw [hc,(chartAt (Coord n) i.1).left_inv (baseMem P ((P.chart i).map_target h))]

lemma tbase {x : X} (h : f x ∈ L.U) :
    L.β (f x) = (L.T.symm x).1 := by
  have hm := L.tmem h
  have ht := L.T.map_target hm
  have he := L.isProduct.2.2.1 _ ht
  rw [L.T.right_inv hm] at he
  rw [L.isProduct.1] at ht
  exact (congrArg L.β he).trans (L.β.right_inv ht.1)

lemma move_id {i : S × Y} {x : X} (hi : x ∈ (P.chart i).source) (h : f x ∈ L.U) :
    L.move i ((P.chart i x).1,P.chart i x) = P.chart i x := by
  unfold move
  dsimp only
  rw [(P.chart i).left_inv hi,coeffBase P hi,(chartAt (Coord n) i.1).left_inv (baseMem P hi),L.tbase h]
  exact congrArg (P.chart i) (L.T.right_inv (L.tmem h))


lemma moveSmooth {i : S × Y} {x : X} (hi : x ∈ (P.chart i).source) (h : f x ∈ L.U) :
    ContDiffAt ℝ ∞ (L.move i) ((P.chart i x).1,P.chart i x) := by
  let z := P.chart i x
  let Z := chartAt (TotalModel n m) x
  let e := P.chart i
  let c := chartAt (Coord n) i.1
  let p := (z.1,z)
  let cp := L.T.symm x
  let A := chartAt (TotalModel n m) cp.2.val
  have ht := L.tmem h
  have hp := L.T.map_target ht
  have hb := baseMem P hi
  have hs : z.1 = c (f x) := coeffBase P hi
  have hz : e.symm z = x := e.left_inv hi
  have htc : L.T cp = x := L.T.right_inv ht
  obtain ⟨K,hK,ek⟩ := L.isProduct.2.2.2.1.2 x ht
  obtain ⟨H,hH,eh⟩ := L.isProduct.2.2.2.1.1 cp hp
  rw [htc] at eh
  have he : ContDiffAt ℝ ∞ (fun q : Coord n × TotalModel n m => Z (e.symm q.2)) p :=
    (P.smooth_coordinates i x hi).2.comp p (f := Prod.snd) contDiffAt_snd
  have hd : ContDiffAt ℝ ∞ (fun w => L.β (c.symm w)) z.1 := by
    rw [hs]
    apply L.B.directSmooth i.1 _ (c.map_source hb)
    rw [c.left_inv hb]
    exact h
  let base := fun q : Coord n × TotalModel n m => L.β (c.symm q.1)
  let input := fun q : Coord n × TotalModel n m => e.symm q.2
  let W := fun q => (base q,(K (Z (input q))).2)
  let R := fun q => (base q,(L.T.symm (input q)).2)
  have hv : base p = cp.1 := by
    change L.β (c.symm z.1) = cp.1
    rw [hs,c.left_inv hb]
    exact L.tbase h
  have hin : input p = x := hz
  have rv : R p = cp := Prod.ext hv (congrArg (fun y => (L.T.symm y).2) hin)
  have wv : W p = (cp.1,A cp.2.val) := by
    unfold W
    rw [hv,hin,← ek.self_of_nhds]
  have hK' : ContDiffAt ℝ ∞ K (Z (input p)) := by rw [hin]; exact hK
  have db : ContDiffAt ℝ ∞ base p := hd.comp p (f := Prod.fst) contDiffAt_fst
  have dk : ContDiffAt ℝ ∞ (fun q => K (Z (input q))) p :=
    hK'.comp p (f := fun q => Z (input q)) he
  have hw : ContDiffAt ℝ ∞ W p := db.prodMk dk.snd
  have hH' : ContDiffAt ℝ ∞ H (W p) := by rw [wv]; exact hH
  have hv' : H (W p) = Z x := by
    rw [wv]
    exact eh.self_of_nhds.symm.trans (congrArg Z htc)
  have hc : ContDiffAt ℝ ∞ (fun w => e (Z.symm w)) (H (W p)) := by
    rw [hv']
    exact (P.smooth_coordinates i x hi).1
  have lin : Tendsto input (𝓝 p) (𝓝 x) := by
    have le : ContinuousAt input p :=
      (e.symm.continuousAt (e.map_source hi)).comp (f := Prod.snd) continuousAt_snd
    have lt := le.tendsto
    rw [hin] at lt
    exact lt
  have lr : Tendsto R (𝓝 p) (𝓝 cp) := by
    have lb : Tendsto base (𝓝 p) (𝓝 cp.1) := by
      rw [← hv]
      exact db.continuousAt.tendsto
    exact lb.prodMk_nhds (continuous_snd.continuousAt.tendsto.comp ((L.T.symm.continuousAt ht).tendsto.comp lin))
  have lt : Tendsto (fun q => L.T (R q)) (𝓝 p) (𝓝 x) := by
    have le := (L.T.continuousAt hp).tendsto.comp lr
    rw [htc] at le
    exact le
  apply (hc.comp p (f := H ∘ W) (hH'.comp p hw)).congr_of_eventuallyEq
  filter_upwards [lin.eventually ek,lr.eventually eh,lt.eventually
    (Z.open_source.eventually_mem (mem_chart_source _ _))] with q hk hq hq'
  change e (L.T (R q)) = e (Z.symm (H (base q,(K (Z (input q))).2)))
  change Z (L.T (R q)) = H (base q,A (L.T.symm (input q)).2.val) at hq
  rw [← hk,← hq,Z.left_inv hq']

lemma liftSmooth {i : S × Y} {x : X} (hi : x ∈ (P.chart i).source) (h : f x ∈ L.U) :
    ContDiffAt ℝ ∞ (L.lift i) (P.chart i x) := by
  have hm := (L.moveSmooth hi h).fderiv_right (m := ∞) (by simp)
  have ds : ContDiffAt ℝ ∞ (fun w : TotalModel n m => (w.1,w)) (P.chart i x) :=
    contDiffAt_fst.prodMk contDiffAt_id
  exact (hm.comp _ (f := fun w : TotalModel n m => (w.1,w)) ds).clm_comp contDiffAt_const

def sectionAt (i : S × Y) (x : X) (a : Coord n) :=
  L.T (L.β ((chartAt (Coord n) i.1).symm a),(L.T.symm x).2)

lemma sliceMove {i : S × Y} {x : X} (hi : x ∈ (P.chart i).source) (a : Coord n) :
    L.move i (a,P.chart i x) = P.chart i (L.sectionAt i x a) := by
  unfold move sectionAt
  dsimp only
  rw [(P.chart i).left_inv hi]

lemma sectionId {i : S × Y} {x : X} (hi : x ∈ (P.chart i).source) (h : f x ∈ L.U) :
    L.sectionAt i x (P.chart i x).1 = x := by
  unfold sectionAt
  rw [coeffBase P hi,(chartAt (Coord n) i.1).left_inv (baseMem P hi),L.tbase h]
  exact L.T.right_inv (L.tmem h)

lemma sectionNear {i : S × Y} {x : X} (hi : x ∈ (P.chart i).source) (h : f x ∈ L.U) :
    Tendsto (L.sectionAt i x) (𝓝 (P.chart i x).1) (𝓝 x) := by
  rw [coeffBase P hi]
  let c := chartAt (Coord n) i.1
  have hm := baseMem P hi
  have hc := (c.symm.continuousAt (c.map_source hm)).tendsto
  rw [c.left_inv hm] at hc
  have hd := (L.β.continuousAt h).tendsto.comp hc
  rw [L.tbase h] at hd
  have he := (L.T.continuousAt (L.T.map_target (L.tmem h))).tendsto.comp
    (hd.prodMk_nhds (tendsto_const_nhds (x := (L.T.symm x).2)))
  rw [L.T.right_inv (L.tmem h)] at he
  exact he

lemma sectionDeriv {i : S × Y} {x : X} (hi : x ∈ (P.chart i).source) (h : f x ∈ L.U) :
    HasFDerivAt (fun a => P.chart i (L.sectionAt i x a)) (L.lift i (P.chart i x))
      (P.chart i x).1 := by
  have d := ((L.moveSmooth hi h).differentiableAt (by simp)).hasFDerivAt
  have hp := hasFDerivAt_prodMk_left (𝕜 := ℝ) (P.chart i x).1 (P.chart i x)
  apply (d.comp (P.chart i x).1 (f := fun a => (a,P.chart i x)) hp).congr_of_eventuallyEq
  exact Eventually.of_forall (fun a => (L.sliceMove hi a).symm)

lemma liftProj {i : S × Y} {x : X} (hi : x ∈ (P.chart i).source) (h : f x ∈ L.U)
    (a : Coord n) : (L.lift i (P.chart i x) a).1 = a := by
  have d := (L.sectionDeriv hi h).fst
  have eq : (fun w => (P.chart i (L.sectionAt i x w)).1) =ᶠ[𝓝 (P.chart i x).1] id := by
    let c := chartAt (Coord n) i.1
    have hm := baseMem P hi
    have hv : (P.chart i x).1 ∈ c.target := by rw [coeffBase P hi]; exact c.map_source hm
    have hc := (c.symm.continuousAt hv).tendsto
    rw [coeffBase P hi,c.left_inv hm] at hc
    have hh := hc.eventually (L.β.open_source.eventually_mem h)
    rw [← coeffBase P hi] at hh
    filter_upwards [hh,c.open_target.eventually_mem hv,
      (L.sectionNear hi h).eventually ((P.chart i).open_source.eventually_mem hi)] with w hw ht hx
    have hs : (L.β (c.symm w),(L.T.symm x).2) ∈ L.T.source := by
      rw [L.isProduct.1]; exact ⟨L.β.map_source hw,mem_univ _⟩
    have hp : f (L.sectionAt i x w) = c.symm w :=
      (L.isProduct.2.2.1 _ hs).trans (L.β.left_inv hw)
    rw [coeffBase P hx,hp,c.right_inv ht]
    rfl
  exact DFunLike.congr_fun (d.unique ((hasFDerivAt_id _).congr_of_eventuallyEq eq)) a

lemma changeDiff (P : ComplexBundle n m Y f) {i j : S × Y} {x : X}
    (hi : x ∈ (P.chart i).source) (hj : x ∈ (P.chart j).source) :
    DifferentiableAt ℝ (fun z => P.chart j ((P.chart i).symm z)) (P.chart i x) := by
  let c := chartAt (TotalModel n m) x
  let e := P.chart i
  have hs : ContDiffAt ℝ ∞ (fun z => P.chart j (c.symm z)) (c (e.symm (e x))) := by
    rw [e.left_inv hi]
    exact (P.smooth_coordinates j x hj).1
  have h := hs.comp (e x) (f := fun z => c (e.symm z)) (P.smooth_coordinates i x hi).2
  have lim := (e.symm.continuousAt (e.map_source hi)).tendsto
  rw [e.left_inv hi] at lim
  apply (h.differentiableAt (by simp)).congr_of_eventuallyEq
  filter_upwards [lim.eventually (c.open_source.eventually_mem (mem_chart_source _ _))] with z hz
  exact congrArg (P.chart j) (c.left_inv hz).symm

lemma liftOverlap {i j : S × Y} {x : X}
    (hi : x ∈ (P.chart i).source) (hj : x ∈ (P.chart j).source) (h : f x ∈ L.U)
    (a : Coord n) :
    L.lift j (P.chart j x)
        (transitionD (chartAt (Coord n) i.1) (chartAt (Coord n) j.1) (f x) a) =
      transitionD (P.chart i) (P.chart j) x (L.lift i (P.chart i x) a) := by
  let c := chartAt (Coord n) i.1
  let d := chartAt (Coord n) j.1
  let R := fun w => d (c.symm w)
  have hm := baseMem P hi
  have hn := baseMem P hj
  have hc : (P.chart i x).1 = c (f x) := coeffBase P hi
  have h₀ : c.symm (c (f x)) ∈ d.source := by rw [c.left_inv hm]; exact hn
  have hr : DifferentiableAt ℝ R (c (f x)) :=
    ((LocalRadial.smoothTransition i.1 j.1 _ (c.map_source hm) h₀).restrict_scalars ℝ).differentiableAt
      (by simp)
  have ds := L.sectionDeriv hi h
  rw [hc] at ds
  have dt := L.sectionDeriv hj h
  have eq : (P.chart j x).1 = R (c (f x)) := by
    unfold R
    rw [c.left_inv hm,coeffBase P hj]
  rw [eq] at dt
  have dx := (changeDiff P hi hj).hasFDerivAt
  have hx : P.chart i x = P.chart i (L.sectionAt i x (c (f x))) := by
    rw [← hc,L.sectionId hi h]
  have dx' := (show HasFDerivAt (fun z => P.chart j ((P.chart i).symm z))
      (transitionD (P.chart i) (P.chart j) x) (P.chart i (L.sectionAt i x (c (f x)))) from
        by rw [← hx]; exact dx)
  have he : (fun a => P.chart j (L.sectionAt j x (R a))) =ᶠ[𝓝 (c (f x))]
      (fun a => P.chart j ((P.chart i).symm (P.chart i (L.sectionAt i x a)))) := by
    have hl := L.sectionNear hi h
    rw [hc] at hl
    have hd := (c.symm.continuousAt (c.map_source hm)).tendsto
    rw [c.left_inv hm] at hd
    filter_upwards [hl.eventually ((P.chart i).open_source.eventually_mem hi),
      hd.eventually (d.open_source.eventually_mem hn)] with v hv hw
    rw [(P.chart i).left_inv hv]
    unfold sectionAt R
    rw [d.left_inv hw]
  exact DFunLike.congr_fun ((dt.comp _ hr.hasFDerivAt).unique
    ((dx'.comp (c (f x)) (f := fun a => P.chart i (L.sectionAt i x a)) ds).congr_of_eventuallyEq he)) a

end CompatibleChart
end ComplexFiberBundle.Geometry.HolomorphicConnections
end
