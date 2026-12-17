import ComplexFiberBundle.Geometry.KahlerFibrations.MovingUnitaryFrames
import ComplexFiberBundle.Geometry.KahlerFibrations.KillingJetUniqueness

noncomputable section
open Set Filter TopologicalSpace
open scoped Topology ContDiff Manifold BigOperators
open NzLean.HolomorphicConnections.RealBundleTransport
open ComplexFiberBundle.Geometry.ParallelTransport
namespace ComplexFiberBundle.Geometry.KahlerFibrations.RadialTransport.Moving

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u w
variable {n m : ℕ} {X S Y : Type u}
  [TopologicalSpace X] [T2Space X] [ChartedSpace (TotalModel n m) X]
  [IsManifold 𝓘(ℝ,TotalModel n m) ∞ X]
  [TopologicalSpace S] [T2Space S] [ChartedSpace (Coord n) S]
  [IsManifold 𝓘(ℂ,Coord n) 1 S]
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace (Coord m) Y]
  [IsManifold 𝓘(ℝ,Coord m) ∞ Y]
  {f : X → S} {P : ComplexBundle n m Y f}
  {M : FiberMetric P} {d : DbarCoefficients n m S Y}
  {o c : S} {U : CoordinateBall n c}


/-- Infinitesimal unitary vector fields in adapted real coordinates.
Off-chart entries do not participate in any test. -/
def realFields (M : FiberMetric P) (o : S) :
    Submodule ℝ (S × Y → FiberAt f o → Coord m) where
  carrier := {W | InfinitesimalUnitary M W}
  zero_mem' := by
    intro j x hx
    refine ⟨fun j' hj' => map_zero _, contDiffAt_const, ?_⟩
    intro v w
    change fderiv ℝ _ _ (0, fderiv ℝ (fun _ : Coord m => (0 : Coord m)) _ v,
      fderiv ℝ (fun _ : Coord m => (0 : Coord m)) _ w) = 0
    simp only [fderiv_const_apply,zero_apply]
    exact map_zero _
  add_mem' := by
    intro A B hA hB j x hx
    obtain ⟨ha,sa,ka⟩ := hA j x hx
    obtain ⟨hb,sb,kb⟩ := hB j x hx
    refine ⟨?_,sa.add sb,?_⟩
    · intro j' hj'
      simp only [Pi.add_apply,map_add,ha j' hj',hb j' hj']
    · intro v w
      let z := (P.chart j x.val).2
      let a := fun t => A j (slice P x j t)
      let b := fun t => B j (slice P x j t)
      let D := fderiv ℝ (sliceReading M j (P.chart j x.val).1) (z,v,w)
      have h := ((sa.differentiableAt (by simp)).hasFDerivAt.add
        (sb.differentiableAt (by simp)).hasFDerivAt).fderiv
      change D ((a + b) z, fderiv ℝ (a+b) z v,fderiv ℝ (a+b) z w) = 0
      change fderiv ℝ (a+b) z = fderiv ℝ a z + fderiv ℝ b z at h
      rw [h]
      change D ((a z, fderiv ℝ a z v, fderiv ℝ a z w) +
        (b z, fderiv ℝ b z v, fderiv ℝ b z w)) = 0
      rw [map_add]
      exact (congrArg₂ (· + ·) (ka v w) (kb v w)).trans (zero_add _)
  smul_mem' := by
    intro r A hA j x hx
    obtain ⟨ha,sa,ka⟩ := hA j x hx
    have hr : ContDiffAt ℝ ∞ (fun _ : Coord m => r) (P.chart j x.val).2 := contDiffAt_const
    refine ⟨?_,hr.smul sa,?_⟩
    · intro j' hj'
      simp only [Pi.smul_apply,map_smul,ha j' hj']
    · intro v w
      let z := (P.chart j x.val).2
      let a := fun t => A j (slice P x j t)
      let D := fderiv ℝ (sliceReading M j (P.chart j x.val).1) (z,v,w)
      have h := ((sa.differentiableAt (by simp)).hasFDerivAt.const_smul r).fderiv
      change D ((r • a) z, fderiv ℝ (r • a) z v,fderiv ℝ (r • a) z w) = 0
      change fderiv ℝ (r • a) z = r • fderiv ℝ a z at h
      rw [h]
      change D (r • (a z, fderiv ℝ a z v, fderiv ℝ a z w)) = 0
      rw [map_smul]
      exact (congrArg (fun t : ℝ × ℝ => r • t) (ka v w)).trans (smul_zero r)

theorem realSpec (W : realFields M o) : InfinitesimalUnitary M W.val := W.property

def realMetric (M : FiberMetric P) (j : S × Y) (s : Coord n) (y : Coord m) :
    Coord m →L[ℝ] Coord m →L[ℝ] ℝ :=
  ((P.J j (s,y)).precomp ℝ).comp (M.form j (s,y))

private theorem metricSmooth (M : FiberMetric P) (j : S × Y) (s : Coord n)
    (p : Coord m) (hp : (s,p) ∈ (P.chart j).target) :
    ContDiffAt ℝ ∞ (realMetric M j s) p := by
  let K : (Coord m →L[ℝ] Coord m) →ₗ[ℝ]
      ((Coord m →L[ℝ] ℝ) →L[ℝ] (Coord m →L[ℝ] ℝ)) :=
    { toFun := fun L => L.precomp ℝ
      map_add' := by
        intro L N
        apply ContinuousLinearMap.ext
        intro A
        apply ContinuousLinearMap.ext
        intro v
        exact map_add A _ _
      map_smul' := by
        intro r L
        apply ContinuousLinearMap.ext
        intro A
        apply ContinuousLinearMap.ext
        intro v
        exact map_smul A r _ }
  have hi : ContDiffAt ℝ ∞ (fun t : Coord m => (s,t)) p :=
    contDiffAt_const.prodMk contDiffAt_id
  have hj := (P.smooth_J j _ hp).comp p hi
  exact (K.toContinuousLinearMap.contDiff.contDiffAt.comp p hj).clm_comp
    ((M.smooth j _ hp).comp p hi)

private theorem metricKilling (M : FiberMetric P) (j : S × Y) (s : Coord n)
    (p : Coord m) (hp : (s,p) ∈ (P.chart j).target) (W : Coord m → Coord m)
    (hk : KillsAt (sliceReading M j s) W p) (v w : Coord m) :
    let g := realMetric M j s
    fderiv ℝ (fun t => g t v w) p (W p) + g p (fderiv ℝ W p v) w +
      g p v (fderiv ℝ W p w) = 0 := by
  let g := realMetric M j s
  let z := (p,v,w)
  let R := sliceReading M j s
  have hi : DifferentiableAt ℝ (fun t : Coord m × Coord m × Coord m => t) z :=
    differentiableAt_id
  have hd := ((metricSmooth M j s p hp).differentiableAt (by simp)).hasFDerivAt
  have hId := (ContinuousLinearMap.id ℝ (Coord m × Coord m × Coord m)).hasFDerivAt (x := z)
  have hg := (((hd.comp z hId.fst).clm_apply hId.snd.fst).clm_apply hId.snd.snd)
  have hg₀ := (hd.clm_apply (hasFDerivAt_const v p)).clm_apply (hasFDerivAt_const w p)
  have hR : DifferentiableAt ℝ R z := by
    have hc := ((differentiableAt_const s).prodMk hi.fst).prodMk
      (((differentiableAt_const (0 : Coord n)).prodMk hi.snd.fst).prodMk
        ((differentiableAt_const (0 : Coord n)).prodMk hi.snd.snd))
    exact (tensorDiff M j _ hp).comp z hc
  have eq := hg.unique hR.hasFDerivAt.snd
  have he := congrArg (fun L : Coord m × Coord m × Coord m →L[ℝ] ℝ =>
    L (W p, fderiv ℝ W p v, fderiv ℝ W p w)) eq
  have hz := congrArg Prod.snd (hk v w)
  dsimp only
  rw [hg₀.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    zero_apply,map_zero,zero_add] at he ⊢
  rw [add_comm (_ + _) _,add_comm (fderiv ℝ (realMetric M j s) p (W p) v w)]
  exact he.trans hz

private lemma realSlice (P : ComplexBundle n m Y f) (j : S × Y)
    (x y : FiberAt f o) (hx : x.val ∈ (P.chart j).source)
    (hy : y.val ∈ (P.chart j).source) :
    (P.chart j y.val).1 = (P.chart j x.val).1 ∧
    slice P y j =ᶠ[𝓝 (P.chart j y.val).2] slice P x j := by
  have he : (P.chart j y.val).1 = (P.chart j x.val).1 := by
    rw [P.chart_eq j _ hx,P.chart_eq j _ hy,x.property,y.property]
  refine ⟨he,?_⟩
  have h : ∀ᶠ t in 𝓝 (P.chart j y.val).2, ((P.chart j y.val).1,t) ∈ (P.chart j).target :=
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) (P.chart j y.val).1 (P.chart j y.val).2).continuousAt.eventually
      ((P.chart j).open_target.eventually_mem ((P.chart j).map_source hy))
  filter_upwards [h] with t ht
  have ht' : ((P.chart j x.val).1,t) ∈ (P.chart j).target := by rw [← he]; exact ht
  obtain ⟨ha,ea⟩ := sliceChart P y j hy _ ht
  obtain ⟨hb,eb⟩ := sliceChart P x j hx _ ht'
  apply Subtype.ext
  apply (P.chart j).injOn ha hb
  rw [ea,eb,he]

def restrictedField (W : realFields M o) (j : S × Y) (x : FiberAt f o) :
    Coord m → Coord m := fun y => W.val j (slice P x j y)

theorem fieldRegular (W : realFields M o) (j : S × Y) (x : FiberAt f o)
    (hx : x.val ∈ (P.chart j).source)
    (v : Coord m) (hv : ((P.chart j x.val).1,v) ∈ (P.chart j).target) :
    ContDiffAt ℝ ∞ (restrictedField W j x) v ∧
      KillsAt (sliceReading M j (P.chart j x.val).1) (restrictedField W j x) v := by
  let y := slice P x j v
  obtain ⟨hy,he⟩ := sliceChart P x j hx v hv
  obtain ⟨_,hs,hk⟩ := realSpec W j y hy
  have hr := (realSlice P j x y hx hy).2
  have hy' : P.chart j y.val = ((P.chart j x.val).1,v) := he
  rw [hy'] at hs hk hr
  have eq : restrictedField W j x =ᶠ[𝓝 v] fun t => W.val j (slice P y j t) := by
    filter_upwards [hr] with t ht
    exact congrArg (W.val j) ht.symm
  refine ⟨hs.congr_of_eventuallyEq eq,?_⟩
  intro u w
  rw [eq.self_of_nhds,eq.fderiv_eq]
  exact hk u w

private theorem realZeroNear (W : realFields M o) (j : S × Y) (x : FiberAt f o)
    (hx : x.val ∈ (P.chart j).source)
    (v : Coord m) (hv : ((P.chart j x.val).1,v) ∈ (P.chart j).target)
    (h0 : fieldJet (restrictedField W j x) v = 0) :
    ∀ᶠ t in 𝓝 v, restrictedField W j x t = 0 := by
  let s := (P.chart j x.val).1
  let D : Set (Coord m) := {t | (s,t) ∈ (P.chart j).target}
  have ho : IsOpen D :=
    (P.chart j).open_target.preimage (continuous_const.prodMk continuous_id)
  refine killingField_zero_near (realMetric M j s) _ ho hv ?_ ?_ ?_ ?_ ?_ h0
  · intro a b
    have h := M.hermitian j (s,v) hv b (P.J j (s,v) a)
    rw [P.square_J j _ hv, map_neg,M.skew j _ hv (P.J j (s,v) b) a, neg_neg] at h
    exact h
  · exact M.positive j _ hv
  · intro a b y hy
    exact (((metricSmooth M j s y hy).clm_apply contDiffAt_const).clm_apply
      contDiffAt_const).contDiffWithinAt
  · intro y hy
    exact (fieldRegular W j x hx y hy).1.contDiffWithinAt
  · intro y hy
    exact metricKilling M j s y hy _ (fieldRegular W j x hx y hy).2

lemma readNear (P : ComplexBundle n m Y f)
    (j : S × Y) (x : FiberAt f o) (hx : x.val ∈ (P.chart j).source) :
    ContinuousAt (fun y : FiberAt f o => (P.chart j y.val).2) x ∧
    ∀ᶠ y : FiberAt f o in 𝓝 x, y.val ∈ (P.chart j).source ∧
      slice P x j (P.chart j y.val).2 = y := by
  have hc : ContinuousAt (fun y : FiberAt f o => y.val) x :=
    continuous_subtype_val.continuousAt
  refine ⟨((P.chart j).continuousAt hx |>.comp hc).snd,?_⟩
  filter_upwards [hc.eventually ((P.chart j).open_source.eventually_mem hx)] with y hy
  exact ⟨hy, (realSlice P j x y hx hy).2.self_of_nhds.symm.trans (sliceCenter P y j hy)⟩

private lemma sliceCont (P : ComplexBundle n m Y f)
    (j : S × Y) (x : FiberAt f o) (hx : x.val ∈ (P.chart j).source)
    (v : Coord m) (hv : ((P.chart j x.val).1,v) ∈ (P.chart j).target) :
    ContinuousAt (slice P x j) v := by
  have h := (sliceSmooth P x j hx v hv).1
  exact tendsto_subtype_rng.2 h

/-- The real slice structure is locally connected, without any
connectedness assumption on the typical fibre. -/
theorem componentNear (P : ComplexBundle n m Y f) (x : FiberAt f o) :
    connectedComponent x ∈ 𝓝 x := by
  obtain ⟨j,hx⟩ := P.covers x.val
  let z := (P.chart j x.val).2
  have hn : ∀ᶠ t in 𝓝 z, ((P.chart j x.val).1,t) ∈ (P.chart j).target :=
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) _ z).continuousAt.eventually
      ((P.chart j).open_target.eventually_mem ((P.chart j).map_source hx))
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hn
  have hc : ContinuousOn (slice P x j) (Metric.ball z r) :=
    fun v hv => (sliceCont P j x hx v (hsub hv)).continuousWithinAt
  have hcon := (convex_ball z r).isPreconnected.image _ hc
  have hm : x ∈ slice P x j '' Metric.ball z r :=
    ⟨z,Metric.mem_ball_self hr,sliceCenter P x j hx⟩
  obtain ⟨h,he⟩ := readNear P j x hx
  filter_upwards [h.tendsto (Metric.ball_mem_nhds z hr),he] with y hy hey
  exact hcon.subset_connectedComponent hm ⟨_,hy,hey.2⟩

def zeroGerms (W : realFields M o) : Set (FiberAt f o) :=
  {x | ∀ᶠ y in 𝓝 x, ∀ j, y.val ∈ (P.chart j).source → W.val j y = 0}

theorem zeroGerms_iff (W : realFields M o) (j : S × Y) (x : FiberAt f o)
    (hx : x.val ∈ (P.chart j).source) :
    x ∈ zeroGerms W ↔ fieldJet (restrictedField W j x) (P.chart j x.val).2 = 0 := by
  constructor
  · intro h
    let z := (P.chart j x.val).2
    have hs := sliceCont P j x hx z ((P.chart j).map_source hx)
    have hz : ∀ᶠ y in 𝓝 (slice P x j z), ∀ k, y.val ∈ (P.chart k).source →
        W.val k y = 0 := by
      rw [sliceCenter P x j hx]
      exact h
    have hn : ∀ᶠ t in 𝓝 z, ((P.chart j x.val).1,t) ∈ (P.chart j).target :=
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) _ z).continuousAt.eventually
        ((P.chart j).open_target.eventually_mem ((P.chart j).map_source hx))
    have h0 : restrictedField W j x =ᶠ[𝓝 z] fun _ => (0 : Coord m) := by
      filter_upwards [hs.eventually hz,hn] with t ht ht'
      exact ht j (sliceChart P x j hx t ht').1
    apply Prod.ext h0.self_of_nhds
    change fderiv ℝ (restrictedField W j x) z = 0
    rw [h0.fderiv_eq]
    simp
  · intro h
    obtain ⟨hc,hr⟩ := readNear P j x hx
    have hz := realZeroNear W j x hx _ ((P.chart j).map_source hx) h
    filter_upwards [hc.eventually hz,hr] with y hy hey
    intro k hk
    have h0 : W.val j y = 0 := by
      unfold restrictedField at hy
      rwa [hey.2] at hy
    rw [← (realSpec W j y hey.1).1 k hk,h0,map_zero]

private lemma germsClopen (W : realFields M o) : IsClopen (zeroGerms W) := by
  have ho : IsOpen (zeroGerms W) := by
    have eq : zeroGerms W = interior
        {y : FiberAt f o | ∀ j, y.val ∈ (P.chart j).source → W.val j y = 0} := by
      ext
      exact mem_interior_iff_mem_nhds.symm
    rw [eq]
    exact isOpen_interior
  have hc : IsClosed (zeroGerms W) := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨j,hj⟩ := P.covers x.val
    obtain ⟨hr,he⟩ := readNear P j x hj
    have hn : fieldJet (restrictedField W j x) (P.chart j x.val).2 ≠ 0 :=
      fun h => hx ((zeroGerms_iff W j x hj).mpr h)
    have hs := (fieldRegular W j x hj _ ((P.chart j).map_source hj)).1
    have hd : ContDiffAt ℝ 1 (fderiv ℝ (restrictedField W j x)) (P.chart j x.val).2 :=
      hs.fderiv_right (by simp)
    have hjc : ContinuousAt (fieldJet (restrictedField W j x)) (P.chart j x.val).2 :=
      hs.continuousAt.prodMk hd.continuousAt
    have ht : ∀ᶠ y : FiberAt f o in 𝓝 x,
        fieldJet (restrictedField W j x) (P.chart j y.val).2 ≠ 0 :=
      hr.tendsto (hjc.tendsto (isClosed_singleton.isOpen_compl.mem_nhds hn))
    filter_upwards [ht,he] with y hy hey
    intro hm
    have hz := (zeroGerms_iff W j y hey.1).mp hm
    have eq : restrictedField W j y =ᶠ[𝓝 (P.chart j y.val).2] restrictedField W j x := by
      filter_upwards [(realSlice P j x y hj hey.1).2] with t h
      exact congrArg (W.val j) h
    unfold fieldJet at hz
    rw [eq.self_of_nhds,eq.fderiv_eq] at hz
    exact hy hz
  constructor <;> assumption

def jetAt (M : FiberMetric P) (x : FiberAt f o) (j : S × Y)
    (hx : x.val ∈ (P.chart j).source) : realFields M o →ₗ[ℝ] KillingJet (Coord m) where
  toFun W := fieldJet (restrictedField W j x) (P.chart j x.val).2
  map_add' A B := by
    refine Prod.ext rfl ?_
    have a := ((realSpec A j x hx).2.1.differentiableAt (by simp)).hasFDerivAt
    have b := ((realSpec B j x hx).2.1.differentiableAt (by simp)).hasFDerivAt
    exact (a.add b).fderiv
  map_smul' r A := by
    refine Prod.ext rfl ?_
    have a := ((realSpec A j x hx).2.1.differentiableAt (by simp)).hasFDerivAt
    exact (a.const_smul r).fderiv

theorem jetVanish (W : realFields M o) (x : FiberAt f o) (j : S × Y)
    (hx : x.val ∈ (P.chart j).source) (h0 : jetAt M x j hx W = 0)
    (y : FiberAt f o) (hy : y ∈ connectedComponent x) (k : S × Y)
    (hk : y.val ∈ (P.chart k).source) : W.val k y = 0 := by
  let Z := zeroGerms W
  have hZ : IsClopen Z := germsClopen W
  have ha : x ∈ Z := (zeroGerms_iff W j x hx).mpr h0
  have hm : y ∈ Z := by
    by_contra hn
    have hp : IsPreconnected (connectedComponent x) := isPreconnected_connectedComponent
    have cover : connectedComponent x ⊆ Z ∪ Zᶜ := fun z _ => Classical.em (z ∈ Z)
    have he := hp Z Zᶜ hZ.isOpen hZ.isClosed.isOpen_compl cover
      ⟨x, mem_connectedComponent, ha⟩ ⟨y, hy, hn⟩
    simp at he
  exact (show ∀ᶠ t in 𝓝 y, ∀ i, t.val ∈ (P.chart i).source → W.val i t = 0
    from hm).self_of_nhds k hk

end ComplexFiberBundle.Geometry.KahlerFibrations.RadialTransport.Moving
end
