import NonlinearBKNMorphism.Geometry.Mabuchi.OrbitHolomorphicLimits
import NonlinearBKNMorphism.Geometry.Mabuchi.ContinuousInversePullback
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

noncomputable section

open Filter Metric TopologicalSpace
open scoped Topology Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
  (Coord Bilinear Patch Forms Bihol MabuchiSpace Kahler pull complexify reverseBihol)

namespace ComplexFiberBundle.Geometry.Mabuchi.OrbitCharts

open OrbitLimits

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

/- Lemma 5.26, Harmonic maps to (H₀,g_{L²}). We use the holomorphic
patch presentation of the fixed class throughout. In particular the
coordinate changes below act on the actual coefficients in MabuchiSpace. -/

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y]

def back (c : Patch n Y) : Y → Coord n := c.inverse.choose

theorem back_left (c : Patch n Y) {z : Coord n} (hz : z ∈ c.dom) :
    back c (c.param z) = z := (c.inverse.choose_spec z hz).1

theorem backData (c : Patch n Y) {y : Y} (hy : y ∈ c.param '' c.dom) :
    back c y ∈ c.dom ∧ c.param (back c y) = y ∧
    MDifferentiableAt 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) (back c) y := by
  obtain ⟨z,hz,rfl⟩ := hy
  refine ⟨?_,congrArg c.param (back_left c hz),(c.inverse.choose_spec z hz).2⟩
  rw [back_left c hz]
  exact hz

theorem openPatchImage (c : Patch n Y) {U : Set (Coord n)}
    (ho : IsOpen U) (hu : U ⊆ c.dom) : IsOpen (c.param '' U) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz,rfl⟩
  have hi : c.param z ∈ c.param '' c.dom := ⟨z,hu hz,rfl⟩
  have hh : back c (c.param z) ∈ U := by
    rw [back_left c (hu hz)]
    exact hz
  filter_upwards [c.openImage.mem_nhds hi,
    (backData c hi).2.2.continuousAt (ho.mem_nhds hh)] with y hy hb
  exact ⟨back c y,hb,(backData c hy).2.1⟩

theorem cover [IsManifold 𝓘(ℂ,Coord n) ⊤ Y] [BorelSpace Y] (y : Y) :
    ∃ c : Patch n Y, y ∈ c.param '' c.dom := by
  classical
  let e := chartAt (Coord n) y
  have hchart : e.MDifferentiable 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) :=
    mdifferentiable_chart y
  let p : Coord n → Y := fun z => if z ∈ e.target then e.symm z else y
  have hp (z : Coord n) (hz : z ∈ e.target) : p z = e.symm z := if_pos hz
  have him : p '' e.target = e.source := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      rw [hp z hz]
      exact e.map_target hz
    · intro hx
      exact ⟨e x,e.map_source hx,(hp _ (e.map_source hx)).trans (e.left_inv hx)⟩
  have hm : Measurable p := by
    refine measurable_of_isOpen ?_
    intro S hS
    have ho : IsOpen (e.target ∩ e.symm ⁻¹' S) := by
      apply isOpen_iff_mem_nhds.mpr
      intro z hz
      exact inter_mem (e.open_target.mem_nhds hz.1)
        ((e.symm.continuousAt hz.1) (hS.mem_nhds hz.2))
    by_cases h : y ∈ S
    · have he : p ⁻¹' S = (e.target ∩ e.symm ⁻¹' S) ∪ e.targetᶜ := by
        ext z
        by_cases hz : z ∈ e.target <;> simp [p,hz,h]
      rw [he]
      exact ho.measurableSet.union e.open_target.measurableSet.compl
    · have he : p ⁻¹' S = e.target ∩ e.symm ⁻¹' S := by
        ext z
        by_cases hz : z ∈ e.target <;> simp [p,hz,h]
      rw [he]
      exact ho.measurableSet
  have hc : Continuous (@complexify n) := by
    apply continuous_pi
    intro i
    exact (Complex.continuous_ofReal.comp (continuous_apply (i,false))).add
      ((Complex.continuous_ofReal.comp (continuous_apply (i,true))).mul continuous_const)
  have hol (z) (hz : z ∈ e.target) :
      MDifferentiableAt 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) p z := by
    have hh : MDifferentiableAt 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) e.symm z :=
      hchart.mdifferentiableAt_symm hz
    apply hh.congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds hz] with u hu
    exact hp u hu
  have inv : ∃ r : Y → Coord n, ∀ z ∈ e.target, r (p z) = z ∧
      MDifferentiableAt 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) r (p z) := by
    refine ⟨e,?_⟩
    intro z hz
    rw [hp z hz]
    exact ⟨e.right_inv hz,hchart.mdifferentiableAt (e.map_target hz)⟩
  have hoi : IsOpen (p '' e.target) := him.symm ▸ e.open_source
  let c : Patch n Y := ⟨e.target,p,e.open_target,hoi,hm.comp hc.measurable,hol,inv⟩
  refine ⟨c,?_⟩
  change y ∈ p '' e.target
  rw [him]
  exact mem_chart_source _ _

def expression (a : Y → Y) (c d : Patch n Y) (z : Coord n) : Coord n :=
  back d (a (c.param z))

theorem expressionDiff (a : Bihol n Y) (c d : Patch n Y) {z : Coord n}
    (hz : z ∈ c.dom) (hy : a.e (c.param z) ∈ d.param '' d.dom) :
    DifferentiableAt ℂ (expression a.e c d) z := by
  have h := (backData d hy).2.2.comp z ((a.hol _).comp z (c.hol _ hz))
  exact mdifferentiableAt_iff_differentiableAt.mp h

variable [BorelSpace Y]

def moved (a : Bihol n Y) (c : Patch n Y) : Patch n Y where
  dom := c.dom
  param := a.e ∘ c.param
  openDom := c.openDom
  openImage := by
    rw [Set.image_comp]
    exact a.e.isOpenMap _ c.openImage
  meas := a.e.continuous.measurable.comp c.meas
  hol := fun z hz => (a.hol _).comp z (c.hol z hz)
  inverse := by
    obtain ⟨r,hr⟩ := c.inverse
    refine ⟨r ∘ a.e.symm,?_⟩
    intro z hz
    have hh : MDifferentiableAt 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) r
        (a.e.symm (a.e (c.param z))) := by
      rw [a.e.symm_apply_apply]
      exact (hr z hz).2
    refine ⟨?_,hh.comp _ (a.invHol _)⟩
    change r (a.e.symm (a.e (c.param z))) = z
    rw [a.e.symm_apply_apply]
    exact (hr z hz).1

theorem pull_moved (a : Bihol n Y) (u : Forms n Y) (c : Patch n Y) :
    pull a u c = u (moved a c) := rfl

theorem pull_reverse (a : Bihol n Y) (u : Forms n Y) :
    pull a (pull (reverseBihol a) u) = u := by
  funext c
  rw [pull_moved,pull_moved]
  have he : moved (reverseBihol a) (moved a c) = c := by
    apply Patch.ext
    · rfl
    · funext z
      exact a.e.symm_apply_apply (c.param z)
  rw [he]

def transport (x : Bilinear n × (Coord n →L[ℝ] Coord n)) : Bilinear n :=
  ((ContinuousLinearMap.compL ℝ (Coord n) (Coord n) ℝ).flip x.2).comp
    (x.1.comp x.2)

private theorem transportSmooth (n : ℕ) : ContDiff ℝ ∞ (@transport n) := by
  exact (((ContinuousLinearMap.compL ℝ (Coord n) (Coord n) ℝ).flip.contDiff).comp
    contDiff_snd).clm_comp (contDiff_fst.clm_comp contDiff_snd)

theorem coefficientLaw (a : Bihol n Y) (c d : Patch n Y)
    {u : Forms n Y} (hu : Kahler u) {z : Coord n}
    (hz : z ∈ c.dom) (hy : a.e (c.param z) ∈ d.param '' d.dom) :
    pull a u c z = transport (u d (expression a.e c d z),
      fderiv ℝ (expression a.e c d) z) := by
  have hd := expressionDiff a c d hz hy
  have hc : ContinuousAt (fun t => a.e (c.param t)) z :=
    a.e.continuous.continuousAt.comp (c.hol z hz).continuousAt
  have he : ∀ᶠ t in 𝓝 z, (moved a c).param t = d.param (expression a.e c d t) := by
    filter_upwards [hc (d.openImage.mem_nhds hy)] with t ht
    exact (backData d ht).2.1.symm
  have ht := hu.2 (moved a c) d z (expression a.e c d) hz
    (backData d hy).1 hd he
  rw [pull_moved]
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  exact ht v w

theorem positiveLaw (a : Bihol n Y) (c d : Patch n Y)
    {u : Forms n Y} (hu : Kahler u) {z : Coord n}
    (hz : z ∈ c.dom) (hy : a.e (c.param z) ∈ d.param '' d.dom) (v : Coord n) :
    let D := fderiv ℝ (expression a.e c d) z
    u d (expression a.e c d z) (D v) (Complex.I • D v) =
      pull a u c z v (Complex.I • v) := by
  have hd := expressionDiff a c d hz hy
  have he : fderiv ℝ (expression a.e c d) z (Complex.I • v) =
      Complex.I • fderiv ℝ (expression a.e c d) z v := by
    rw [(hd.hasFDerivAt.restrictScalars ℝ).fderiv]
    exact map_smul (fderiv ℂ (expression a.e c d) z) Complex.I v
  rw [coefficientLaw a c d hu hz hy]
  change _ = u d (expression a.e c d z)
    (fderiv ℝ (expression a.e c d) z v)
    (fderiv ℝ (expression a.e c d) z (Complex.I • v))
  rw [he]

private theorem pullJets {P : Type} [TopologicalSpace P] (a : P → Bihol n Y)
    (ha : Continuous (fun t : P × Y => (a t.1).e t.2))
    {u : Forms n Y} (hu : Kahler u) (c : Patch n Y) (p : P)
    (z : Coord n) (hz : z ∈ c.dom) (k : ℕ) :
    SpatialJets k (fun b => pull (a b) u c) (p,z) := by
  let d := moved (a p) c
  let v : P × Coord n → Y := fun t => (a t.1).e (c.param t.2)
  let l (b : P) := expression (a b).e c d
  have hv (t : P × Coord n) (ht : t.2 ∈ c.dom) : ContinuousAt v t :=
    (ha.tendsto (t.1,c.param t.2)).comp ((continuous_fst.tendsto t).prodMk_nhds
      ((c.hol _ ht).continuousAt.tendsto.comp (continuous_snd.tendsto t)))
  have hbase : v (p,z) ∈ d.param '' d.dom := ⟨z,hz,rfl⟩
  have hnear : ∀ᶠ t in 𝓝 (p,z), t.2 ∈ c.dom ∧ v t ∈ d.param '' d.dom := by
    have hin : ∀ᶠ t in 𝓝 (p,z), t.2 ∈ c.dom :=
      (continuous_snd.tendsto (p,z)) (c.openDom.mem_nhds hz)
    have hout : ∀ᶠ t in 𝓝 (p,z), v t ∈ d.param '' d.dom :=
      hv (p,z) hz (d.openImage.mem_nhds hbase)
    exact hin.and hout
  have hl : SpatialJets (k+1) l (p,z) := by
    apply holomorphicJets
    filter_upwards [hnear] with t ht
    exact ⟨(backData d ht.2).2.2.continuousAt.comp (hv t ht.1),
      expressionDiff (a t.1) c d ht.1 ht.2⟩
  have hdom : l p z ∈ d.dom := (backData d hbase).1
  have hcoeff : SpatialJets k (fun _ : P => u d) (p,l p z) := by
    apply SpatialJets.fixed
    filter_upwards [d.openDom.mem_nhds hdom] with t ht
    exact (hu.1 d).1.contDiffAt (d.openDom.mem_nhds ht)
  have hpair := (hl.lower.comp hcoeff).pair hl.diff
  have ht := hpair.post (transport (n := n))
    (Eventually.of_forall fun _ => (transportSmooth n).contDiffAt)
  refine ht.congr ?_
  filter_upwards [hnear] with t h
  exact (coefficientLaw (a t.1) c d hu h.1 h.2).symm

/-- Pullback is continuous on any jointly continuous holomorphic family.
The target carries precisely the smooth patch topology used in the
inverse-pullback theorem. -/
theorem continuousPull {P : Type} [TopologicalSpace P] (a : P → Bihol n Y)
    (ha : Continuous (fun t : P × Y => (a t.1).e t.2))
    {w0 : Forms n Y} (w : MabuchiSpace w0) (b : P → MabuchiSpace w0)
    (hb : ∀ p, (b p).val = pull (a p) w.val) :
    letI : TopologicalSpace (MabuchiSpace w0) := mabuchiPatchTopology w0
    Continuous b := by
  letI : TopologicalSpace (MabuchiSpace w0) := mabuchiPatchTopology w0
  refine continuous_generateFrom_iff.mpr ?_
  rintro W ⟨c,K,r,V,hK,hc,hV,rfl⟩
  change IsOpen {p | ∀ z ∈ K, iteratedFDeriv ℝ r ((b p).val c) z ∈ V}
  simp only [hb]
  apply SpatialJets.compactTestOpen K hK
  intro p hp z hz
  exact (pullJets a ha w.property.2.1 c p z (hc hz) r).iterate
    (hV.mem_nhds (hp z hz))

private theorem valueOpen {w0 : Forms n Y} (c : Patch n Y)
    (K : Set (Coord n)) (hK : IsCompact K) (hc : K ⊆ c.dom)
    (U : Set (Bilinear n)) (hU : IsOpen U) :
    letI : TopologicalSpace (MabuchiSpace w0) := mabuchiPatchTopology w0
    IsOpen {w : MabuchiSpace w0 | ∀ z ∈ K, w.val c z ∈ U} := by
  letI : TopologicalSpace (MabuchiSpace w0) := mabuchiPatchTopology w0
  let T := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Coord n) (Bilinear n)
  let ev : T → Bilinear n := fun A => A 0
  have hev : Continuous ev := by
    refine continuous_iff_continuousAt.mpr ?_
    intro A
    refine Metric.continuousAt_iff.mpr ?_
    intro ε hε
    refine ⟨ε,hε,?_⟩
    intro B hB
    rw [dist_eq_norm] at hB ⊢
    have hh := (B-A).le_opNorm (0 : Fin 0 → Coord n)
    have hle : ‖ev B - ev A‖ ≤ ‖B-A‖ := by
      simpa [ev] using hh
    exact hle.trans_lt hB
  apply TopologicalSpace.GenerateOpen.basic
  exact ⟨c,K,0,ev ⁻¹' U,hK,hc,hU.preimage hev,rfl⟩

theorem valueLimit {ι : Type*} {l : Filter ι} {w0 : Forms n Y}
    (u : ι → MabuchiSpace w0) (w : MabuchiSpace w0) :
    letI : TopologicalSpace (MabuchiSpace w0) := mabuchiPatchTopology w0
    Tendsto u l (𝓝 w) → ∀ (c : Patch n Y) (z : Coord n), z ∈ c.dom →
      Tendsto (fun p : ι × Coord n => (u p.1).val c p.2)
        (l ×ˢ 𝓝 z) (𝓝 (w.val c z)) := by
  letI : TopologicalSpace (MabuchiSpace w0) := mabuchiPatchTopology w0
  intro h c z hz S hS
  obtain ⟨U,hU,ho,hu⟩ := _root_.mem_nhds_iff.mp hS
  have hc : ContinuousAt (w.val c) z :=
    ((w.property.2.1.1 c).1.contDiffAt (c.openDom.mem_nhds hz)).continuousAt
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (c.openDom.mem_nhds hz) (hc (ho.mem_nhds hu)))
  have hk := valueOpen (w0 := w0) c (closedBall z r) (isCompact_closedBall _ _)
    (fun _ he => (hs he).1) U ho
  have hm : w ∈ {q : MabuchiSpace w0 | ∀ y ∈ closedBall z r, q.val c y ∈ U} :=
    fun _ hy => (hs hy).2
  have hu' : {i : ι | ∀ y ∈ closedBall z r, (u i).val c y ∈ U} ∈ l :=
    h (hk.mem_nhds hm)
  change {p : ι × Coord n | (u p.1).val c p.2 ∈ S} ∈ l ×ˢ 𝓝 z
  exact mem_of_superset (rectangle hu' (closedBall_mem_nhds z hr))
    (fun p hp => hU (hp.1 _ hp.2))

theorem uniqueLimit {ι : Type*} {l : Filter ι} [l.NeBot] {w0 : Forms n Y}
    (u : ι → MabuchiSpace w0) (v w : MabuchiSpace w0) :
    letI : TopologicalSpace (MabuchiSpace w0) := mabuchiPatchTopology w0
    Tendsto u l (𝓝 v) → Tendsto u l (𝓝 w) → v = w := by
  letI : TopologicalSpace (MabuchiSpace w0) := mabuchiPatchTopology w0
  intro hv hw
  apply Subtype.ext
  funext c z
  by_cases hz : z ∈ c.dom
  · exact tendsto_nhds_unique (valueLimit u v hv c z hz) (valueLimit u w hw c z hz)
  · exact ((v.property.2.1.1 c).2.1 z hz).trans ((w.property.2.1.1 c).2.1 z hz).symm

end ComplexFiberBundle.Geometry.Mabuchi.OrbitCharts

end