import ComplexFiberBundle.Geometry.HolomorphicConnections.MotionPreservesVerticalJ
import Mathlib.Geometry.Manifold.PartitionOfUnity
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


/-- Local products all use the same actual fiber of P and intertwine exactly P.J. -/
structure CompatibleAtlas (P : ComplexBundle n m Y f) (b : S) where
  chart : S → CompatibleChart P b
  center : ∀ s, s ∈ (chart s).U

theorem compatibleAtlas_iff : Isotrivial P b ↔ Nonempty (CompatibleAtlas P b) := by
  constructor
  · intro h
    choose B T ht using h
    exact ⟨⟨fun s => ⟨B s,T s,(ht s).2⟩,fun s => (ht s).1⟩⟩
  · rintro ⟨L⟩ s
    exact ⟨(L.chart s).B,(L.chart s).T,L.center s,(L.chart s).isProduct⟩

namespace CompatibleAtlas
open CompatibleChart
variable (L : CompatibleAtlas P b)


/-- Composition in the *same* vertical complex bundle. -/
lemma composeFiber {s t r : S} {F : FiberAt f s → FiberAt f t}
    {G : FiberAt f t → FiberAt f r} (hf : FiberHolomorphic P F)
    (hg : FiberHolomorphic P G) : FiberHolomorphic P (G ∘ F) := by
  constructor
  · intro p
    obtain ⟨i,hi⟩ := P.covers p.val
    obtain ⟨j,hj⟩ := P.covers (F p).val
    have cf := (levelMapSmooth (transportLevelAt P i p hi)
      (transportLevelAt P j _ hj) hf.1).1
    obtain ⟨H,hH,eH⟩ := hf.1 p
    obtain ⟨K,hK,eK⟩ := hg.1 (F p)
    refine ⟨K ∘ H,?_,?_⟩
    · have hv := eH.self_of_nhds.2
      exact (show ContDiffAt ℝ ∞ K (H (chartAt (TotalModel n m) p.val p.val)) from
        by rw [← hv]; exact hK).comp _ hH
    · filter_upwards [eH,cf.tendsto.eventually eK] with x hx hy
      exact ⟨hy.1,hy.2.trans (congrArg K hx.2)⟩
  · intro p i j hi hj v
    exact betweenSlices F G hf hg p i j hi hj v

/-- The local products form a compatible atlas in the original vertical J.
In particular all transition maps and their inverses are biholomorphic
endomorphisms of the fixed reference fiber. -/
theorem transition (i j s : S) (hi : s ∈ (L.chart i).U) (hj : s ∈ (L.chart j).U) :
    ∃ e : FiberAt f b ≃ FiberAt f b,
      (∀ y, ((L.chart j).T.symm ((L.chart i).T ((L.chart i).β s,y))).2 = e y) ∧
      (∀ y, ((L.chart i).T.symm ((L.chart j).T ((L.chart j).β s,y))).2 = e.symm y) ∧
      FiberHolomorphic P e.toFun ∧ FiberHolomorphic P e.invFun := by
  obtain ⟨F,hF,hf,ef,ff⟩ := (L.chart i).isProduct.2.2.2.2 ⟨s,hi⟩
  obtain ⟨G,hG,hg,eg,gg⟩ := (L.chart j).isProduct.2.2.2.2 ⟨s,hj⟩
  refine ⟨F.trans G.symm,?_,?_,composeFiber (F := F.toFun) (G := G.invFun) hF hg,
    composeFiber (F := G.toFun) (G := F.invFun) hG hf⟩
  · intro y
    exact (congrArg (fun z => ((L.chart j).T.symm z).2) (ef y)).trans (gg (F y))
  · intro y
    exact (congrArg (fun z => ((L.chart i).T.symm z).2) (eg y)).trans (ff (G y))


abbrev baseCoord (n : ℕ) [ChartedSpace (Coord n) S] (i : S × Y) (z : TotalModel n m) :=
  (chartAt (Coord n) i.1).symm z.1

lemma baseAt {i : S × Y} {x : X} (h : x ∈ (P.chart i).source) :
    baseCoord n i (P.chart i x) = f x := by
  unfold baseCoord
  rw [coeffBase P h,(chartAt (Coord n) i.1).left_inv (baseMem P h)]

structure Weights (L : CompatibleAtlas P b) where
  ρ : SmoothPartitionOfUnity S 𝓘(ℝ,Coord n) S univ
  sub : ρ.IsSubordinate (fun s => (L.chart s).U)

theorem weightsExist [SigmaCompactSpace S] : Nonempty (Weights L) := by
  letI : IsManifold 𝓘(ℝ,Coord n) ∞ S :=
    NonlinearHodge.PaperGeometry.Submersion.underlyingRealManifold (E := Coord n) (X := S)
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,Coord n)
    isClosed_univ (fun s => (L.chart s).U) (fun s => (L.chart s).β.open_source)
    (fun x _ => mem_iUnion.mpr ⟨x,L.center x⟩)
  exact ⟨⟨ρ,hρ⟩⟩

namespace Weights

variable {L : CompatibleAtlas P b} (W : Weights L)

def mean (i : S × Y) (z : TotalModel n m) : Mat n m :=
  ∑ a ∈ W.ρ.finsupport (baseCoord n i z),
    W.ρ a (baseCoord n i z) • (L.chart a).lift i z

lemma inside {s a : S} (h : a ∈ W.ρ.finsupport s) : s ∈ (L.chart a).U :=
  W.sub a (subset_tsupport _ ((W.ρ.mem_finsupport s).mp h))

lemma meanAt {i : S × Y} {x : X} (hi : x ∈ (P.chart i).source) (d : Coord n) :
    W.mean i (P.chart i x) d =
    ∑ a ∈ W.ρ.finsupport (f x), W.ρ a (f x) • (L.chart a).lift i (P.chart i x) d := by
  unfold mean
  rw [baseAt hi]
  simp only [sum_apply,smul_apply]

lemma meanProj {i : S × Y} {x : X} (hi : x ∈ (P.chart i).source) (d : Coord n) :
    (W.mean i (P.chart i x) d).1 = d := by
  let F := ContinuousLinearMap.fst ℝ (Coord n) (Coord m)
  rw [W.meanAt hi]
  change F _ = _
  rw [map_sum]
  calc
    _ = ∑ a ∈ W.ρ.finsupport (f x), W.ρ a (f x) • d := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [map_smul]
      exact congrArg (W.ρ a (f x) • ·) ((L.chart a).liftProj hi (W.inside ha) d)
    _ = d := by rw [← Finset.sum_smul,W.ρ.sum_finsupport _ (mem_univ _),one_smul]

lemma meanOverlap {i j : S × Y} {x : X} (hi : x ∈ (P.chart i).source)
    (hj : x ∈ (P.chart j).source) (d : Coord n) :
    W.mean j (P.chart j x)
      (transitionD (chartAt (Coord n) i.1) (chartAt (Coord n) j.1) (f x) d) =
    transitionD (P.chart i) (P.chart j) x (W.mean i (P.chart i x) d) := by
  rw [W.meanAt hj,W.meanAt hi,map_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [map_smul,(L.chart a).liftOverlap hi hj (W.inside ha)]

lemma meanSmooth {i : S × Y} {x : X} (hi : x ∈ (P.chart i).source) :
    ContDiffAt ℝ ∞ (W.mean i) (P.chart i x) := by
  letI : IsManifold 𝓘(ℝ,Coord n) ∞ S :=
    NonlinearHodge.PaperGeometry.Submersion.underlyingRealManifold (E := Coord n) (X := S)
  let c := chartAt (Coord n) i.1
  let z := P.chart i x
  have hv : z.1 ∈ c.target := by
    change (P.chart i x).1 ∈ c.target
    rw [coeffBase P hi]
    exact c.map_source (baseMem P hi)
  have hx : baseCoord n i z = f x := baseAt hi
  have hc : ContMDiffOn 𝓘(ℝ,Coord n) 𝓘(ℝ,Coord n) ∞ c.symm c.target := contMDiffOn_chart_symm
  have hf : ContMDiffAt 𝓘(ℝ,TotalModel n m) 𝓘(ℝ,Coord n) ∞ Prod.fst z :=
    contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst
  have hs : ContMDiffAt 𝓘(ℝ,TotalModel n m) 𝓘(ℝ,Coord n) ∞ (baseCoord n i) z :=
    (hc.contMDiffAt (c.open_target.mem_nhds hv)).comp z (f := Prod.fst) hf
  have lim := hs.continuousAt.tendsto
  rw [hx] at lim
  let Q := fun a w => W.ρ a (baseCoord n i w) • (L.chart a).lift i w
  have sm (a : S) : ContDiffAt ℝ ∞ (Q a) z := by
    by_cases h : f x ∈ (L.chart a).U
    · have hw : ContDiffAt ℝ ∞ (fun w => W.ρ a (baseCoord n i w)) z :=
        contMDiffAt_iff_contDiffAt.mp (((W.ρ a).contMDiff _).comp z hs)
      exact hw.smul ((L.chart a).liftSmooth hi h)
    · have hw : (W.ρ a : S → ℝ) =ᶠ[𝓝 (f x)] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp (fun e => h (W.sub a e))
      apply (contDiffAt_const (c := (0 : Mat n m))).congr_of_eventuallyEq
      filter_upwards [lim.eventually hw] with w he
      change W.ρ a (baseCoord n i w) = 0 at he
      unfold Q
      rw [he,zero_smul]
  have hs' : ContDiffAt ℝ ∞ (fun w => ∑ a ∈ W.ρ.fintsupport (f x), Q a w) z :=
    ContDiffAt.sum (f := Q) (fun a _ => sm a)
  apply hs'.congr_of_eventuallyEq
  filter_upwards [lim.eventually (W.ρ.eventually_finsupport_subset (f x))] with w hw
  apply Finset.sum_subset hw
  intro a _ ha
  have ho : W.ρ a (baseCoord n i w) = 0 := by
    simpa only [SmoothPartitionOfUnity.mem_finsupport,Function.mem_support,not_not] using ha
  rw [ho,zero_smul]

def patchConnection : OneZeroConnection P :=
  ofMaps P W.mean (fun _ _ hx => W.meanSmooth hx) (fun _ _ hx => W.meanProj hx)
    (fun _ _ _ hi hj => W.meanOverlap hi hj)

lemma patchH (i : S × Y) (d : Coord n) (z : TotalModel n m) :
    H W.patchConnection i d z = W.mean i z d :=
  DFunLike.congr_fun (recover (W.mean i z)) d

lemma patchSlope {i : S × Y} {x : X} (hi : x ∈ (P.chart i).source) (d : Coord n)
    (v : Coord m) :
    fiberLin W.patchConnection i d (P.chart i x) v =
      ∑ a ∈ W.ρ.finsupport (f x),
        W.ρ a (f x) • slope ((L.chart a).lift i) d (P.chart i x) v := by
  let z := P.chart i x
  let F (a : S) (w : Coord m) := ((L.chart a).lift i (z.1,w) d).2
  let I := W.ρ.finsupport (f x)
  have hd (a) (ha : a ∈ I) : DifferentiableAt ℝ (F a) z.2 := by
    have hs : ContDiffAt ℝ ∞ (fun w : Coord m => (z.1,w)) z.2 :=
      contDiffAt_const.prodMk contDiffAt_id
    have hk := (L.chart a).liftSmooth hi (W.inside ha)
    exact (((hk.comp z.2 (f := fun w => (z.1,w)) hs).clm_apply
      (contDiffAt_const (c := d))).snd.differentiableAt (by simp))
  have dd := HasFDerivAt.fun_sum (u := I)
    (A := fun a => W.ρ a (f x) • F a)
    (A' := fun a => W.ρ a (f x) • fderiv ℝ (F a) z.2)
    (fun a ha => (hd a ha).hasFDerivAt.const_smul _)
  have eq : (fun w => (H W.patchConnection i d (z.1,w)).2) =
      (fun w => ∑ a ∈ I, (W.ρ a (f x) • F a) w) := by
    funext w
    rw [W.patchH]
    have he : baseCoord n i (z.1,w) = f x := baseAt hi
    let Q := ContinuousLinearMap.snd ℝ (Coord n) (Coord m)
    change Q (W.mean i (z.1,w) d) = _
    unfold mean
    rw [he,sum_apply,map_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [smul_apply,map_smul]
    rfl
  change fderiv ℝ (fun w => (H W.patchConnection i d (z.1,w)).2) z.2 v = _
  rw [eq,dd.fderiv,sum_apply]
  rfl

lemma patchPreserves : PreservesVerticalJ W.patchConnection := by
  have point (i : S × Y) (x : X) (hi : x ∈ (P.chart i).source) (d : Coord n)
      (v : Coord m) : defect W.patchConnection i d (P.chart i x) v = 0 := by
    unfold defect rate
    let ev := (ContinuousLinearMap.id ℝ (Coord m →L[ℝ] Coord m)).flip v
    apply sub_eq_zero.mpr
    change ev (fderiv ℝ (P.J i) _ (H _ i d _)) + _ = _
    rw [W.patchH,W.meanAt hi,W.patchSlope hi,W.patchSlope hi,map_sum,map_sum,map_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    rw [map_smul,map_smul,map_smul,←smul_add]
    exact congrArg (W.ρ a (f x) • ·) ((L.chart a).localPreserves hi (W.inside ha) d v)
  intro i z hz d v
  have h := point i _ ((P.chart i).map_target hz) d v
  rw [(P.chart i).right_inv hz] at h
  exact h

end Weights

theorem existence [SecondCountableTopology S] (h : Isotrivial P b) :
    ∃ A : OneZeroConnection P, Lifting A (-j0 n) ∧ Lifting A (j0 n) := by
  letI : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace (Coord n) S
  letI : SigmaCompactSpace S := sigmaCompactSpace_of_locallyCompact_secondCountable
  obtain ⟨L⟩ := compatibleAtlas_iff.mp h
  obtain ⟨W⟩ := weightsExist L
  exact ⟨W.patchConnection,(section_criterion _).mpr W.patchPreserves⟩

end CompatibleAtlas
end ComplexFiberBundle.Geometry.HolomorphicConnections
end
