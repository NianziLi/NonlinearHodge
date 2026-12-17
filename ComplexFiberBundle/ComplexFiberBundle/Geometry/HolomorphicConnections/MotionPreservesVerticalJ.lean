import ComplexFiberBundle.Geometry.HolomorphicConnections.MotionInCompatibleCharts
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


namespace CompatibleChart
variable (L : CompatibleChart P b)

/-- Tangent transport between two slices of one local product is
complex linear for the original, possibly variable vertical structure. -/
lemma betweenSlices {s t : S} (F : FiberAt f s → FiberAt f b)
    (G : FiberAt f b → FiberAt f t)
    (hF : FiberHolomorphic P F) (hG : FiberHolomorphic P G) (p : FiberAt f s)
    (i j : S × Y) (hi : p.val ∈ (P.chart i).source) (hj : (G (F p)).val ∈ (P.chart j).source)
    (v : Coord m) :
    let D := fderiv ℝ
      (levelMap (P.chart i) (chartAt (Coord n) i.1 s) p (P.chart j) (G ∘ F)) (P.chart i p.val).2
    P.J j (P.chart j (G (F p)).val) (D v) = D (P.J i (P.chart i p.val) v) := by
  obtain ⟨k,hk⟩ := P.covers (F p).val
  let A := fderiv ℝ
    (levelMap (P.chart i) (chartAt (Coord n) i.1 s) p (P.chart k) F) (P.chart i p.val).2
  let B := fderiv ℝ
    (levelMap (P.chart k) (chartAt (Coord n) k.1 b) (F p) (P.chart j) G) (P.chart k (F p).val).2
  intro D
  have he (w) : B (A w) = D w :=
    levelMapChain (transportLevelAt P i _ hi) (transportLevelAt P k _ hk)
      (transportLevelAt P j _ hj) hF.1 hG.1 w
  have ha : P.J k (P.chart k (F p).val) (A v) = A (P.J i (P.chart i p.val) v) :=
    hF.2 p i k hi hk v
  have hb : P.J j (P.chart j (G (F p)).val) (B (A v)) =
      B (P.J k (P.chart k (F p).val) (A v)) := hG.2 (F p) k j hk hj (A v)
  rw [← he,← he,hb,ha]

def vder (i : S × Y) (a : Coord n) (z : TotalModel n m) (v : Coord m) :=
  (fderiv ℝ (L.move i) (a,z) (0,(0,v))).2

lemma vderEq {i : S × Y} {a : Coord n} {z : TotalModel n m}
    (hd : DifferentiableAt ℝ (L.move i) (a,z)) (v : Coord m) :
    L.vder i a z v =
      fderiv ℝ (fun w => (L.move i (a,(z.1,w))).2) z.2 v := by
  have hw := hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2
  have hp := (hasFDerivAt_const (𝕜 := ℝ) a z.2).prodMk hw
  have e := hd.hasFDerivAt.comp z.2 (f := fun w => (a,(z.1,w))) hp
  exact DFunLike.congr_fun e.snd.fderiv.symm v

lemma inverseCoord {i : S × Y} {x : X} (hi : x ∈ (P.chart i).source) :
    let p : FiberAt f (f x) := ⟨x,rfl⟩
    ∀ᶠ w in 𝓝 (P.chart i x).2,
      (levelPoint (P.chart i) (chartAt (Coord n) i.1 (f x)) p w).val =
        (P.chart i).symm ((P.chart i x).1,w) := by
  intro p
  have h := transportLevelAt P i p hi
  have sl : ContinuousAt (fun w : Coord m => ((P.chart i x).1,w)) (P.chart i x).2 :=
    continuousAt_const.prodMk continuousAt_id
  filter_upwards [sl.tendsto.eventually ((P.chart i).open_target.eventually_mem
    ((P.chart i).map_source hi))] with w hw
  rw [← coeffBase P hi]
  exact levelPoint_val (P.chart i) _ p (by rw [coeffBase P hi]; exact h.2.1) hw

lemma vPreserved {i : S × Y} {x : X} (hi : x ∈ (P.chart i).source) (h : f x ∈ L.U)
    {a : Coord n} (ha : (chartAt (Coord n) i.1).symm a ∈ L.U)
    (hj : L.sectionAt i x a ∈ (P.chart i).source)
    (hd : DifferentiableAt ℝ (L.move i) (a,P.chart i x)) (v : Coord m) :
    P.J i (L.move i (a,P.chart i x)) (L.vder i a (P.chart i x) v) =
      L.vder i a (P.chart i x) (P.J i (P.chart i x) v) := by
  let p : FiberAt f (f x) := ⟨x,rfl⟩
  let t := (chartAt (Coord n) i.1).symm a
  obtain ⟨E,_,hE,_,he⟩ := L.isProduct.2.2.2.2 ⟨f x,h⟩
  obtain ⟨G,hG,_,hg,_⟩ := L.isProduct.2.2.2.2 ⟨t,ha⟩
  have hp (q : FiberAt f (f x)) :
      L.sectionAt i q.val a = (G (E.symm q)).val := by
    unfold sectionAt
    rw [he q]
    exact hg _
  have hv : L.sectionAt i x a = (G (E.symm p)).val := hp p
  have ht : (G (E.symm p)).val ∈ (P.chart i).source := hv ▸ hj
  have H := betweenSlices E.invFun G.toFun hE hG p i i hi ht v
  have hc := inverseCoord (P := P) hi
  have eq : (fun w => (L.move i (a,((P.chart i x).1,w))).2) =ᶠ[𝓝 (P.chart i x).2]
      (levelMap (P.chart i) (chartAt (Coord n) i.1 (f x)) p (P.chart i) (G ∘ E.symm)) := by
    filter_upwards [hc] with w hw
    let q := levelPoint (P.chart i) (chartAt (Coord n) i.1 (f x)) p w
    change q.val = _ at hw
    change (P.chart i (L.sectionAt i ((P.chart i).symm ((P.chart i x).1,w)) a)).2 =
      (P.chart i (G (E.symm q)).val).2
    rw [←hw,hp q]
  rw [L.vderEq hd,L.vderEq hd,eq.fderiv_eq,L.sliceMove hi a,hv]
  exact H

lemma vIdentity {i : S × Y} {x : X} (hi : x ∈ (P.chart i).source) (h : f x ∈ L.U)
    (v : Coord m) : L.vder i (P.chart i x).1 (P.chart i x) v = v := by
  rw [L.vderEq ((L.moveSmooth hi h).differentiableAt (by simp))]
  have eq : (fun w => (L.move i ((P.chart i x).1,((P.chart i x).1,w))).2) =ᶠ[𝓝 (P.chart i x).2] id := by
    have sl : ContinuousAt (fun w : Coord m => ((P.chart i x).1,w)) (P.chart i x).2 :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [inverseCoord (P := P) hi,sl.tendsto.eventually
      ((P.chart i).open_target.eventually_mem ((P.chart i).map_source hi))] with w hw ht
    let q := levelPoint (P.chart i) (chartAt (Coord n) i.1 (f x)) (⟨x,rfl⟩ : FiberAt f (f x)) w
    change q.val = _ at hw
    have hs : f q.val ∈ L.U := by rw [q.property]; exact h
    have hc : (P.chart i x).1 = chartAt (Coord n) i.1 (f q.val) := by
      rw [q.property]; exact coeffBase P hi
    change (P.chart i (L.sectionAt i ((P.chart i).symm ((P.chart i x).1,w)) (P.chart i x).1)).2 = w
    rw [←hw]
    have hp : L.sectionAt i q.val (P.chart i x).1 = q.val := by
      unfold sectionAt
      rw [hc,(chartAt (Coord n) i.1).left_inv (by rw [q.property]; exact baseMem P hi),L.tbase hs]
      exact L.T.right_inv (L.tmem hs)
    rw [hp,hw]
    exact congrArg Prod.snd ((P.chart i).right_inv ht)
  rw [eq.fderiv_eq,fderiv_id]
  rfl

def slope (M : TotalModel n m → Mat n m) (d : Coord n) (z : TotalModel n m) (v : Coord m) :=
  fderiv ℝ (fun w => (M (z.1,w) d).2) z.2 v

lemma vderSlope {i : S × Y} {z : TotalModel n m}
    (hd : ContDiffAt ℝ ∞ (L.move i) (z.1,z)) (d : Coord n) (v : Coord m) :
    DifferentiableAt ℝ (fun a => L.vder i a z v) z.1 ∧
      fderiv ℝ (fun a => L.vder i a z v) z.1 d = slope (L.lift i) d z v := by
  let W := Coord n × TotalModel n m
  let D := fderiv ℝ (L.move i)
  let p := (z.1,z)
  let ev (w : W) : (W →L[ℝ] TotalModel n m) →L[ℝ] TotalModel n m :=
    (ContinuousLinearMap.id ℝ (W →L[ℝ] TotalModel n m)).flip w
  have hf : ContDiffAt ℝ ∞ D p := hd.fderiv_right (by simp)
  have h (w : W) :
      HasFDerivAt (fun q => D q w) ((ev w).comp (fderiv ℝ D p)) p :=
    (ev w).hasFDerivAt.comp p (hf.differentiableAt (by simp)).hasFDerivAt
  have ha := (h (0,(0,v))).snd.comp z.1 (f := fun a => (a,z))
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z)
  have hb := (h (d,0)).snd.comp z.2 (f := fun w => (z.1,(z.1,w)))
    ((hasFDerivAt_const (𝕜 := ℝ) z.1 z.2).prodMk
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2))
  refine ⟨ha.differentiableAt,?_⟩
  calc
    _ = (fderiv ℝ D p (d,0) (0,(0,v))).2 := DFunLike.congr_fun ha.fderiv d
    _ = (fderiv ℝ D p (0,(0,v)) (d,0)).2 :=
      congrArg Prod.snd (hd.isSymmSndFDerivAt (by simp) (d,0) (0,(0,v)))
    _ = _ := DFunLike.congr_fun hb.fderiv.symm v

lemma localPreserves {i : S × Y} {x : X} (hi : x ∈ (P.chart i).source) (h : f x ∈ L.U)
    (d : Coord n) (v : Coord m) :
    let z := P.chart i x
    fderiv ℝ (P.J i) z (L.lift i z d) v + P.J i z (slope (L.lift i) d z v) =
      slope (L.lift i) d z (P.J i z v) := by
  intro z
  let c := chartAt (Coord n) i.1
  let g := fun a => L.move i (a,z)
  let K := fun a => P.J i (g a)
  let V := fun v a => L.vder i a z v
  have hd := L.moveSmooth hi h
  have eq : (fun a => K a (V v a)) =ᶠ[𝓝 z.1] V (P.J i z v) := by
    have hm := baseMem P hi
    have hc : Tendsto c.symm (𝓝 z.1) (𝓝 (f x)) := by
      have he := (c.symm.continuousAt (c.map_source hm)).tendsto
      rw [c.left_inv hm] at he
      rw [show z.1 = c (f x) from coeffBase P hi]
      exact he
    have h₁ : ContinuousAt (fun a => (a,z)) z.1 := continuousAt_id.prodMk continuousAt_const
    filter_upwards [hc.eventually (L.β.open_source.eventually_mem h),
      (L.sectionNear hi h).eventually ((P.chart i).open_source.eventually_mem hi),
      h₁.tendsto.eventually ((hd.of_le (m := 1) (by simp)).eventually (by simp))] with a ha hj hda
    exact L.vPreserved hi h ha hj (hda.differentiableAt (by simp)) v
  have gm : g z.1 = z := L.move_id hi h
  have dg : HasFDerivAt g (L.lift i z) z.1 :=
    (hd.differentiableAt (by simp)).hasFDerivAt.comp z.1 (f := fun a => (a,z))
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z)
  have dj : HasFDerivAt (P.J i) (fderiv ℝ (P.J i) z) (g z.1) := by
    rw [gm]; exact ((P.smooth_J i _ ((P.chart i).map_source hi)).differentiableAt
      (by simp)).hasFDerivAt
  have de := (dj.comp z.1 dg).clm_apply (L.vderSlope hd d v).1.hasFDerivAt
  have e := DFunLike.congr_fun (de.fderiv.symm.trans eq.fderiv_eq) d
  change P.J i (g z.1) (fderiv ℝ (fun a => L.vder i a z v) z.1 d) +
    fderiv ℝ (P.J i) z (L.lift i z d) (L.vder i z.1 z v) =
      fderiv ℝ (fun a => L.vder i a z (P.J i z v)) z.1 d at e
  rw [gm,L.vIdentity hi h,(L.vderSlope hd d v).2,
    (L.vderSlope hd d (P.J i z v)).2,add_comm] at e
  exact e

end CompatibleChart
end ComplexFiberBundle.Geometry.HolomorphicConnections
end
