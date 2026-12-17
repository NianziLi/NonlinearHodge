import ComplexFiberBundle.Geometry.ParallelTransport.AdaptedHorizontalField
import ComplexFiberBundle.Geometry.ParallelTransport.InitialFlowBounds

/-!
Li–Sheng, arXiv:2602.13838v3, §3.2, proof of Lemma 3.15.
We express the real differential on actual fibers in adapted coordinates.
The vertical complex structure gives the complex linearity of coordinate
changes. Germs permit composition without global choices of charts.
-/

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
open NzLean.HolomorphicConnections.RealBundleTransport

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Geometry.ParallelTransport.LiftLinearity

variable {n m : ℕ}

def ComplexAt (g : Coord m → Coord m) (u : Coord m) : Prop :=
  DifferentiableAt ℝ g u ∧
    ∀ v : Coord m, fderiv ℝ g u (Complex.I • v) = Complex.I • fderiv ℝ g u v

theorem complexFrom {g : Coord m → Coord m} {u : Coord m}
    {L : Coord m →L[ℝ] Coord m} (h : HasFDerivAt g L u)
    (hc : ∀ v, L (Complex.I • v) = Complex.I • L v) : ComplexAt g u := by
  refine ⟨h.differentiableAt,?_⟩
  intro v
  rw [h.fderiv]
  exact hc v

theorem complexCongr {g h : Coord m → Coord m} {u : Coord m}
    (hg : ComplexAt g u) (he : h =ᶠ[𝓝 u] g) : ComplexAt h u :=
  complexFrom (hg.1.hasFDerivAt.congr_of_eventuallyEq he) hg.2

theorem complexComp {g h : Coord m → Coord m} {u : Coord m}
    (hg : ComplexAt g u) (hh : ComplexAt h (g u)) : ComplexAt (h ∘ g) u := by
  apply complexFrom (hh.1.hasFDerivAt.comp u hg.1.hasFDerivAt)
  intro v
  change fderiv ℝ h (g u) (fderiv ℝ g u (Complex.I • v)) =
    Complex.I • fderiv ℝ h (g u) (fderiv ℝ g u v)
  rw [hg.2 v,hh.2]

theorem realAction (r : ℝ) (v : Coord m) : r • v = (r : ℂ) • v := by
  funext j
  exact Algebra.smul_def r (v j)

theorem smulOfI (L : Coord m →L[ℝ] Coord m) (v : Coord m)
    (h : L (Complex.I • v) = Complex.I • L v) (c : ℂ) :
    L (c • v) = c • L v := by
  have he : c • v = c.re • v + c.im • (Complex.I • v) := by
    rw [realAction,realAction,smul_smul,← add_smul,Complex.re_add_im]
  rw [he,map_add,map_smul,map_smul,h,realAction,realAction,
    smul_smul,← add_smul,Complex.re_add_im]

section Overlaps

variable {M : Type*} {E : Type*} [TopologicalSpace M]
  [NormedAddCommGroup E]

private theorem throughEq (e d k : OpenPartialHomeomorph M E) {x : M}
    (he : x ∈ e.source) (hd : x ∈ d.source) :
    (fun z => k (e.symm z)) =ᶠ[𝓝 (e x)]
      ((fun z => k (d.symm z)) ∘ (fun z => d (e.symm z))) := by
  have h : e.symm (e x) ∈ d.source := by
    rw [e.left_inv he]
    exact hd
  have hm : ∀ᶠ z in 𝓝 (e x), e.symm z ∈ d.source :=
    (e.symm.continuousAt (e.map_source he)).preimage_mem_nhds
      (d.open_source.mem_nhds h)
  filter_upwards [hm] with z hz
  exact congrArg k (d.left_inv hz).symm

variable [NormedSpace ℝ E]

private theorem derivVia (e d k : OpenPartialHomeomorph M E) {x : M}
    (he : x ∈ e.source) (hd : x ∈ d.source) {L R : E →L[ℝ] E}
    (h₁ : HasFDerivAt (fun z => d (e.symm z)) L (e x))
    (h₂ : HasFDerivAt (fun z => k (d.symm z)) R (d x)) :
    HasFDerivAt (fun z => k (e.symm z)) (R.comp L) (e x) := by
  have h : HasFDerivAt (fun z => k (d.symm z)) R (d (e.symm (e x))) := by
    rw [e.left_inv he]
    exact h₂
  have hc : HasFDerivAt
      ((fun z => k (d.symm z)) ∘ (fun z => d (e.symm z))) (R.comp L) (e x) :=
    h.comp (e x) h₁
  exact hc.congr_of_eventuallyEq (throughEq e d k he hd)

private theorem differentiableVia (e d k : OpenPartialHomeomorph M E) {x : M}
    (he : x ∈ e.source) (hd : x ∈ d.source)
    (h₁ : ContDiffAt ℝ ∞ (fun z => d (e.symm z)) (e x))
    (h₂ : ContDiffAt ℝ ∞ (fun z => k (d.symm z)) (d x)) :
    DifferentiableAt ℝ (fun z => k (e.symm z)) (e x) :=
  (derivVia e d k he hd (h₁.differentiableAt (by simp)).hasFDerivAt
    (h₂.differentiableAt (by simp)).hasFDerivAt).differentiableAt

end Overlaps

universe u
variable {X S Y : Type u}
  [TopologicalSpace X] [T2Space X] [ChartedSpace (TotalModel n m) X]
  [IsManifold 𝓘(ℝ,TotalModel n m) ∞ X]
  [TopologicalSpace S] [T2Space S] [ChartedSpace (Coord n) S]
  [IsManifold 𝓘(ℂ,Coord n) 1 S]
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace (Coord m) Y]
  [IsManifold 𝓘(ℝ,Coord m) ∞ Y]
  {f : X → S}

theorem chartContaining (P : ComplexBundle n m Y f) (x : X) :
    ∃ i : S × Y, x ∈ (P.chart i).source := by
  let i : S × Y := (f x,(P.triv (f x) x).2)
  refine ⟨i,(P.chart_source i x).mpr ?_⟩
  exact ⟨P.mem_patch (f x),mem_chart_source (Coord m) (P.triv (f x) x).2⟩

variable {P : ComplexBundle n m Y f}

theorem fiberCoordinates (K : AdaptedBundleChart P) {s : S} (p : FiberAt f s)
    (hp : p.val ∈ K.total.source) :
    K.total p.val = (K.base s,(K.total p.val).2) :=
  Prod.ext ((K.projection p.val hp).trans (congrArg K.base p.property)) rfl

/-- The inverse adapted coordinate change takes a vertical tangent into
an actual vertical tangent in the real bundle trivialization. -/
private theorem verticalInput (K : AdaptedBundleChart P) {s : S}
    (p : FiberAt f s) (hp : p.val ∈ K.total.source)
    (i : S × Y) (hi : p.val ∈ (P.chart i).source)
    {R : TotalModel n m →L[ℝ] TotalModel n m}
    (dr : HasFDerivAt (fun z => P.chart i (K.total.symm z)) R (K.total p.val))
    (v : Coord m) : (R (0,v)).1 = 0 := by
  let b := K.base s
  let u := (K.total p.val).2
  have hs : s ∈ K.base.source := by
    have h := K.base_source p.val hp
    rwa [p.property] at h
  have he : (b,u) = K.total p.val := (fiberCoordinates K p hp).symm
  have ht : (b,u) ∈ K.total.target := by
    rw [he]
    exact K.total.map_source hp
  have hm : K.total.symm (b,u) ∈ (P.chart i).source := by
    rw [he,K.total.left_inv hp]
    exact hi
  have cc : ContinuousAt (fun z : Coord m => K.total.symm (b,z)) u :=
    (K.total.symm.continuousAt ht).comp (fixedFirst b u).continuousAt
  have hnear : ∀ᶠ z in 𝓝 u, K.total.symm (b,z) ∈ (P.chart i).source :=
    cc.preimage_mem_nhds ((P.chart i).open_source.mem_nhds hm)
  have htarget : ∀ᶠ z in 𝓝 u, (b,z) ∈ K.total.target :=
    (fixedFirst b u).continuousAt.preimage_mem_nhds (K.total.open_target.mem_nhds ht)
  have dr' : HasFDerivAt (fun z => P.chart i (K.total.symm z)) R (b,u) := by
    rw [he]
    exact dr
  let pr := ContinuousLinearMap.fst ℝ (Coord n) (Coord m)
  have hd : HasFDerivAt (fun z : Coord m => (P.chart i (K.total.symm (b,z))).1)
      (pr.comp (R.comp (ContinuousLinearMap.inr ℝ (Coord n) (Coord m)))) u :=
    pr.hasFDerivAt.comp u (dr'.comp u (fixedFirst b u))
  have hzero : HasFDerivAt (fun z : Coord m => (P.chart i (K.total.symm (b,z))).1)
      (0 : Coord m →L[ℝ] Coord n) u := by
    apply (hasFDerivAt_const (𝕜 := ℝ) (chartAt (Coord n) i.1 s) u).congr_of_eventuallyEq
    filter_upwards [htarget,hnear] with z hz hzi
    exact (congrArg Prod.fst (P.chart_eq i _ hzi)).trans
      (congrArg (chartAt (Coord n) i.1) (K.sliceFiber hs (v := z) hz))
  exact congrArg (fun M : Coord m →L[ℝ] Coord n => M v) (hd.unique hzero)

/-- Complex linearity of an adapted change of fiber coordinates follows
by passing through the given vertical complex structure J. -/
private theorem linearOverlap (K L : AdaptedBundleChart P) {s : S}
    (p : FiberAt f s) (hp : p.val ∈ K.total.source) (hl : p.val ∈ L.total.source) :
    ComplexAt (fun v => (L.total (K.total.symm (K.base s,v))).2) (K.total p.val).2 := by
  let x := p.val
  obtain ⟨i,hi⟩ := chartContaining P x
  let e := P.chart i
  let d := chartAt (TotalModel n m) x
  have hd : x ∈ d.source := mem_chart_source _ _
  have hP := P.smooth_coordinates i x hi
  have hK := K.smooth_coordinates x hp
  have hL := L.smooth_coordinates x hl
  let DK := fderiv ℝ (fun z => K.total (e.symm z)) (e x)
  let DL := fderiv ℝ (fun z => L.total (e.symm z)) (e x)
  let R := fderiv ℝ (fun z => e (K.total.symm z)) (K.total x)
  let D := fderiv ℝ (fun z => L.total (K.total.symm z)) (K.total x)
  have dk : HasFDerivAt (fun z => K.total (e.symm z)) DK (e x) :=
    (differentiableVia e d K.total hi hd hP.2 hK.1).hasFDerivAt
  have dl : HasFDerivAt (fun z => L.total (e.symm z)) DL (e x) :=
    (differentiableVia e d L.total hi hd hP.2 hL.1).hasFDerivAt
  have dr : HasFDerivAt (fun z => e (K.total.symm z)) R (K.total x) :=
    (differentiableVia K.total d e hp hd hK.2 hP.1).hasFDerivAt
  have dt : HasFDerivAt (fun z => L.total (K.total.symm z)) D (K.total x) :=
    (differentiableVia K.total d L.total hp hd hK.2 hL.1).hasFDerivAt
  have hchain (w : TotalModel n m) : D (DK w) = DL w :=
    congrArg (fun M : TotalModel n m →L[ℝ] TotalModel n m => M w)
      ((derivVia e K.total L.total hi hp dk dt).unique dl)
  have right (w : TotalModel n m) : DK (R w) = w := by
    have hid : HasFDerivAt (fun z => K.total (K.total.symm z))
        (ContinuousLinearMap.id ℝ (TotalModel n m)) (K.total x) := by
      apply (ContinuousLinearMap.id ℝ (TotalModel n m)).hasFDerivAt.congr_of_eventuallyEq
      filter_upwards [K.total.open_target.mem_nhds (K.total.map_source hp)] with z hz
      exact K.total.right_inv hz
    exact congrArg (fun M : TotalModel n m →L[ℝ] TotalModel n m => M w)
      ((derivVia K.total e K.total hp hi dr dk).unique hid)
  let J := P.J i (e x)
  have hk (v : Coord m) : DK (0,J v) = (0,Complex.I • (DK (0,v)).2) :=
    K.vertical_complex i x hi hp v
  have hl' (v : Coord m) : DL (0,J v) = (0,Complex.I • (DL (0,v)).2) :=
    L.vertical_complex i x hi hl v
  have hv (v : Coord m) : (D (0,Complex.I • v)).2 = Complex.I • (D (0,v)).2 := by
    let a := (R (0,v)).2
    have ha : (0,a) = R (0,v) :=
      Prod.ext (verticalInput K p hp i hi dr v).symm rfl
    have hb : DK (0,a) = (0,v) := (congrArg DK ha).trans (right (0,v))
    have hc : DK (0,J a) = (0,Complex.I • v) := by
      rw [hk a,hb]
    have h₁ : D (0,v) = DL (0,a) :=
      (congrArg D hb.symm).trans (hchain (0,a))
    have h₂ : D (0,Complex.I • v) = DL (0,J a) :=
      (congrArg D hc.symm).trans (hchain (0,J a))
    rw [h₂,h₁,hl' a]
  have dt' : HasFDerivAt (fun z => L.total (K.total.symm z)) D
      (K.base s,(K.total p.val).2) := by
    rw [← fiberCoordinates K p hp]
    exact dt
  let snd := ContinuousLinearMap.snd ℝ (Coord n) (Coord m)
  have df : HasFDerivAt (fun v => (L.total (K.total.symm (K.base s,v))).2)
      (snd.comp (D.comp (ContinuousLinearMap.inr ℝ (Coord n) (Coord m))))
      (K.total p.val).2 :=
    snd.hasFDerivAt.comp (K.total p.val).2
      (dt'.comp (K.total p.val).2 (fixedFirst (K.base s) (K.total p.val).2))
  exact complexFrom df hv

def InCoordinates {s : S} (K : AdaptedBundleChart P)
    (q : Coord m → FiberAt f s) (u : Coord m) : Prop :=
  (∀ᶠ z in 𝓝 u, (q z).val ∈ K.total.source) ∧
    ComplexAt (fun z => (K.total (q z).val).2) u

def FiberGerm (P : ComplexBundle n m Y f) {s : S}
    (q : Coord m → FiberAt f s) (u : Coord m) : Prop :=
  ∃ K : AdaptedBundleChart P, InCoordinates K q u

def Preserves (P : ComplexBundle n m Y f) {s t : S}
    (F : FiberAt f s → FiberAt f t) (p : FiberAt f s) : Prop :=
  ∀ (q : Coord m → FiberAt f s) (u : Coord m), q u = p →
    FiberGerm P q u → FiberGerm P (F ∘ q) u

private theorem inChart {s : S} {q : Coord m → FiberAt f s} {u : Coord m}
    (hg : FiberGerm P q u) (L : AdaptedBundleChart P)
    (hl : (q u).val ∈ L.total.source) : InCoordinates L q u := by
  obtain ⟨K,hK,hc⟩ := hg
  have hk : (q u).val ∈ K.total.source := hK.self_of_nhds
  let v (z : Coord m) := (K.total (q z).val).2
  have hfix (z : Coord m) (hz : (q z).val ∈ K.total.source) :
      K.total.symm (K.base s,v z) = (q z).val :=
    (congrArg K.total.symm (fiberCoordinates K (q z) hz).symm).trans
      (K.total.left_inv hz)
  have ht : (K.base s,v u) ∈ K.total.target := by
    have he : (K.base s,v u) = K.total (q u).val := (fiberCoordinates K (q u) hk).symm
    rw [he]
    exact K.total.map_source hk
  have cv : ContinuousAt v u := hc.1.continuousAt
  have cp : ContinuousAt (fun z => (K.base s,v z)) u := continuousAt_const.prodMk cv
  have cs : ContinuousAt (fun z => K.total.symm (K.base s,v z)) u :=
    ContinuousAt.comp (f := fun z => (K.base s,v z)) (g := K.total.symm)
      (K.total.symm.continuousAt ht) cp
  have hmem : K.total.symm (K.base s,v u) ∈ L.total.source := by
    rw [hfix u hk]
    exact hl
  have hstay : ∀ᶠ z in 𝓝 u, K.total.symm (K.base s,v z) ∈ L.total.source :=
    cs.preimage_mem_nhds (L.total.open_source.mem_nhds hmem)
  constructor
  · filter_upwards [hK,hstay] with z hz he
    rwa [hfix z hz] at he
  · apply complexCongr (complexComp hc (linearOverlap K L (q u) hk hl))
    filter_upwards [hK] with z hz
    exact congrArg (fun x : X => (L.total x).2) (hfix z hz).symm

theorem preservesId (P : ComplexBundle n m Y f) {s : S} (p : FiberAt f s) :
    Preserves P id p := fun _ _ _ h => h

theorem preservesComp {s t r : S} {F : FiberAt f s → FiberAt f t}
    {G : FiberAt f t → FiberAt f r} {p : FiberAt f s}
    (hf : Preserves P F p) (hg : Preserves P G (F p)) : Preserves P (G ∘ F) p :=
  fun q u he hq => hg (F ∘ q) u (congrArg F he) (hf q u he hq)

/-- A local inverse fiber section supplied by the variation equation
suffices for the chain rule on the actual fibers. -/
theorem preservesByChart {s t : S} {F : FiberAt f s → FiberAt f t}
    {p : FiberAt f s} (K : AdaptedBundleChart P) (V : Set (Coord m))
    (σ : Coord m → FiberAt f s) (hp : p.val ∈ K.total.source)
    (hV : V ∈ 𝓝 (K.total p.val).2)
    (hi : ∀ z ∈ V, (σ z).val ∈ K.total.source ∧ K.total (σ z).val = (K.base s,z))
    (ho : ∀ z ∈ V, (F (σ z)).val ∈ K.total.source)
    (hd : ComplexAt (fun z => (K.total (F (σ z)).val).2) (K.total p.val).2) :
    Preserves P F p := by
  intro q u he hg
  have hq := inChart hg K (by rw [he]; exact hp)
  let v (z : Coord m) := (K.total (q z).val).2
  have hv : v u = (K.total p.val).2 :=
    congrArg (fun a : FiberAt f s => (K.total a.val).2) he
  have cv : ContinuousAt v u := hq.2.1.continuousAt
  have hm : ∀ᶠ z in 𝓝 u, v z ∈ V :=
    cv.preimage_mem_nhds (show V ∈ 𝓝 (v u) by rw [hv]; exact hV)
  have heq : ∀ᶠ z in 𝓝 u, σ (v z) = q z := by
    filter_upwards [hm,hq.1] with z hz hk
    obtain ⟨h₁,h₂⟩ := hi (v z) hz
    have e : K.total (σ (v z)).val = K.total (q z).val :=
      h₂.trans (fiberCoordinates K (q z) hk).symm
    apply Subtype.ext
    exact (K.total.left_inv h₁).symm.trans
      ((congrArg K.total.symm e).trans (K.total.left_inv hk))
  have hd' : ComplexAt (fun z => (K.total (F (σ z)).val).2) (v u) := by
    rw [hv]
    exact hd
  refine ⟨K,?_,complexCongr (complexComp hq.2 hd') ?_⟩
  · filter_upwards [hm,heq] with z hz e
    change (F (q z)).val ∈ K.total.source
    rw [← e]
    exact ho _ hz
  · filter_upwards [heq] with z e
    exact congrArg (fun a : FiberAt f s => (K.total (F a).val).2) e.symm

/-- The inverse of the adapted fiber coordinate on its open domain.
Its value outside that domain does not affect the derivative. -/
def parameter {s : S} (K : AdaptedBundleChart P) (p : FiberAt f s)
    (v : Coord m) : FiberAt f s := by
  classical
  exact if h : s ∈ K.base.source ∧ (K.base s,v) ∈ K.total.target then
    ⟨K.total.symm (K.base s,v),K.sliceFiber h.1 (v := v) h.2⟩ else p

private theorem parameterSpec {s : S} (K : AdaptedBundleChart P)
    (p : FiberAt f s) (hp : p.val ∈ K.total.source) :
    parameter K p (K.total p.val).2 = p ∧
      FiberGerm P (parameter K p) (K.total p.val).2 := by
  classical
  let u := (K.total p.val).2
  have hs : s ∈ K.base.source := by
    have h := K.base_source p.val hp
    rwa [p.property] at h
  have he : K.total p.val = (K.base s,u) := fiberCoordinates K p hp
  have hu : (K.base s,u) ∈ K.total.target := by
    rw [← he]
    exact K.total.map_source hp
  have ev (v : Coord m) (hv : (K.base s,v) ∈ K.total.target) :
      (parameter K p v).val = K.total.symm (K.base s,v) := by
    simp only [parameter,dite_eq_left (And.intro hs hv)]
  have ht : ∀ᶠ v in 𝓝 u, (K.base s,v) ∈ K.total.target :=
    (fixedFirst (K.base s) u).continuousAt.preimage_mem_nhds
      (K.total.open_target.mem_nhds hu)
  constructor
  · apply Subtype.ext
    change (parameter K p u).val = p.val
    rw [ev u hu,← he,K.total.left_inv hp]
  · refine ⟨K,?_,?_⟩
    · filter_upwards [ht] with v hv
      rw [ev v hv]
      exact K.total.map_target hv
    · have hid : ComplexAt (fun v : Coord m => v) u :=
        complexFrom (ContinuousLinearMap.id ℝ (Coord m)).hasFDerivAt (fun _ => rfl)
      apply complexCongr hid
      filter_upwards [ht] with v hv
      rw [ev v hv,K.total.right_inv hv]

/-- The actual real fiber differential in every pair of adapted endpoint
coordinates commutes with every complex scalar. Both endpoint charts
exist, and the coordinate expression is defined on a neighborhood. -/
def ComplexLinearFiberDifferential (P : ComplexBundle n m Y f) {s t : S}
    (F : FiberAt f s → FiberAt f t) (p : FiberAt f s) : Prop :=
  (∃ K : AdaptedBundleChart P, p.val ∈ K.total.source) ∧
  (∃ L : AdaptedBundleChart P, (F p).val ∈ L.total.source) ∧
  ∀ (K L : AdaptedBundleChart P), p.val ∈ K.total.source →
    (F p).val ∈ L.total.source →
    let u := (K.total p.val).2
    let g := fun v => (L.total (F (parameter K p v)).val).2
    (∀ᶠ v in 𝓝 u, (F (parameter K p v)).val ∈ L.total.source) ∧
    DifferentiableAt ℝ g u ∧
    ∀ (c : ℂ) (v : Coord m), fderiv ℝ g u (c • v) = c • fderiv ℝ g u v

theorem differentialOfPreserves {s t : S} {F : FiberAt f s → FiberAt f t}
    {p : FiberAt f s} (h : Preserves P F p)
    (hp : ∃ K : AdaptedBundleChart P, p.val ∈ K.total.source)
    (hq : ∃ L : AdaptedBundleChart P, (F p).val ∈ L.total.source) :
    ComplexLinearFiberDifferential P F p := by
  refine ⟨hp,hq,?_⟩
  intro K L hk hl
  obtain ⟨he,hg⟩ := parameterSpec K p hk
  have him := h (parameter K p) (K.total p.val).2 he hg
  have hm : ((F ∘ parameter K p) (K.total p.val).2).val ∈ L.total.source := by
    rw [Function.comp_apply,he]
    exact hl
  obtain ⟨hs,hc⟩ := inChart him L hm
  exact ⟨hs,hc.1,fun c v => smulOfI _ v (hc.2 v) c⟩

end ComplexFiberBundle.Geometry.ParallelTransport.LiftLinearity
end
