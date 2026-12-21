import NonlinearBKNMorphism.Geometry.Mabuchi.SmoothAutomorphismInversion

noncomputable section

open NzLean.NonlinearHarmonicMetrics.ClosedAutomorphismSubgroupInDiff
  (Diffeos smoothTopology automorphisms autZero)
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
  (Coord Bilinear Patch Forms Bihol Kahler H0 MabuchiSpace pull)
open Filter TopologicalSpace MeasureTheory
open scoped Manifold Topology ContDiff

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Geometry.Mabuchi

open SpatialJets (chainAt through here nearAgain alongSlice compactTestOpen)
open AutCharts (act invAut coords continuous_act continuous_invAut inv_mem_autZero
  forwardCoordinates realSmooth)

/- Source: Harmonic maps to (H₀,g_{L²}), proof of Lemma 5.26, line 2205.
The orbit parametrization uses the inverse diffeomorphism. We use the
period presentation of the fixed Kähler class and its actual coordinate
coefficients on holomorphic patches. -/

section Coefficients

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y]

/-- Compact-open smooth topology in the patch presentation. Its subbasic
tests run over every patch, every compact subset of its open domain and
every order of the real derivative of the bilinear coefficient. -/
def mabuchiPatchTopology (w0 : Forms n Y) : TopologicalSpace (MabuchiSpace w0) :=
  TopologicalSpace.generateFrom
    {W | ∃ (c : Patch n Y) (K : Set (Coord n)) (r : ℕ)
      (V : Set (ContinuousMultilinearMap ℝ (fun _ : Fin r => Coord n) (Bilinear n))),
      IsCompact K ∧ K ⊆ c.dom ∧ IsOpen V ∧
      W = {w : MabuchiSpace w0 | ∀ z ∈ K, iteratedFDeriv ℝ r (w.val c) z ∈ V}}

/-- In coordinates this sends (B,D) to the bilinear form (u,v) ↦ B(Du,Dv). -/
private def transport (t : Bilinear n × (Coord n →L[ℝ] Coord n)) : Bilinear n :=
  ((ContinuousLinearMap.compL ℝ (Coord n) (Coord n) ℝ).flip t.2).comp
    (t.1.comp t.2)

private theorem transport_smooth (n : ℕ) : ContDiff ℝ ∞ (transport (n := n)) := by
  let L := (ContinuousLinearMap.compL ℝ (Coord n) (Coord n) ℝ).flip
  have h1 : ContDiff ℝ ∞
      (fun t : Bilinear n × (Coord n →L[ℝ] Coord n) => L t.2) :=
    L.contDiff.comp contDiff_snd
  have h2 : ContDiff ℝ ∞
      (fun t : Bilinear n × (Coord n →L[ℝ] Coord n) => t.1.comp t.2) :=
    contDiff_fst.clm_comp contDiff_snd
  exact h1.clm_comp h2

end Coefficients

section Component

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [IsManifold 𝓘(ℂ, Coord n) ⊤ Y] [T2Space Y] [SecondCountableTopology Y]
  [CompactSpace Y]

private def includeAut (g : AutZeroPoint n Y) : SmoothAut n Y :=
  ⟨g.val,by
    obtain ⟨a,_,he⟩ := g.property
    rw [← he]
    exact a.property⟩

private def inverseParam (g : AutZeroPoint n Y) : SmoothAut n Y :=
  invAut (includeAut g)

private theorem continuous_inverseParam :
    letI : TopologicalSpace (Diffeos (mabuchiManifold n Y)) :=
      smoothTopology (mabuchiManifold n Y)
    Continuous (inverseParam : AutZeroPoint n Y → SmoothAut n Y) := by
  letI : TopologicalSpace (Diffeos (mabuchiManifold n Y)) :=
    smoothTopology (mabuchiManifold n Y)
  have hv : Continuous (fun g : AutZeroPoint n Y => g.val) := continuous_subtype_val
  have hi : Continuous (includeAut : AutZeroPoint n Y → SmoothAut n Y) :=
    hv.subtype_mk (fun g => (includeAut g).property)
  exact (continuous_invAut (n := n) (Y := Y)).comp hi

def inverseBiholOfComponent (g : AutZeroPoint n Y) : Bihol n Y :=
  biholOfAutZero n Y g.val⁻¹ (inv_mem_autZero g.val g.property)

private theorem inverseBihol_apply (g : AutZeroPoint n Y) (x : Y) :
    (inverseBiholOfComponent g).e x = act (inverseParam g) x := rfl

variable [MeasurableSpace Y] [BorelSpace Y]

/-- The actual inverse pullback with preservation of the reference class
supplied by the identity-component theorem. -/
def inversePullbackOnClass (w0 om : Forms n Y) (h : H0 w0 om)
    (g : AutZeroPoint n Y) : MabuchiSpace w0 :=
  ⟨pull (inverseBiholOfComponent g) om,
    autZeroPreservesKahlerClass n Y w0 om h g.val⁻¹ (inv_mem_autZero g.val g.property)⟩

private theorem movedPatch (b : Bihol n Y) (c : Patch n Y) (om : Forms n Y) :
    ∃ d : Patch n Y, pull b om c = om d ∧ d.dom = c.dom ∧ d.param = b.e ∘ c.param := by
  unfold pull
  exact ⟨_,rfl,rfl,rfl⟩

private theorem fixedHol {P : Type} [TopologicalSpace P] (a : P) (z : Coord n)
    (k : ℕ) {f : Coord n → Coord n}
    (h : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ f w) :
    SpatialJets k (fun _ : P => f) (a,z) :=
  SpatialJets.fixed k ((nearAgain h).mono fun _ hw => realSmooth hw)

private theorem patchEvaluation {P : Type} [TopologicalSpace P]
    (u : P → SmoothAut n Y) (a : P) (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) :
    letI : TopologicalSpace (Diffeos (mabuchiManifold n Y)) :=
      smoothTopology (mabuchiManifold n Y)
    Continuous u →
    ContinuousAt (fun t : P × Coord n => act (u t.1) (c.param t.2)) (a,z) := by
  letI : TopologicalSpace (Diffeos (mabuchiManifold n Y)) :=
    smoothTopology (mabuchiManifold n Y)
  intro hu
  exact chainAt (a,z) (fun t : P × Coord n => (u t.1,c.param t.2))
    (fun t : SmoothAut n Y × Y => act t.1 t.2)
    ((hu.comp continuous_fst).continuousAt.prodMk
      (chainAt (a,z) Prod.snd c.param continuous_snd.continuousAt
        (c.hol z hz).continuousAt)) (continuous_act (n := n) (Y := Y)).continuousAt

/-- Pass from the fixed atlas of the diffeomorphism topology to any input
patch and any holomorphic output coordinate defined on an open image.
The equality with the composite of the three coordinate maps holds on a
joint neighborhood of the chosen parameter and input point. -/
private theorem patchCoordinates {P : Type} [TopologicalSpace P]
    (u : P → SmoothAut n Y) (a : P) (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom)
    (R : Y → Coord n) (U : Set Y) (hU : IsOpen U)
    (hR : ∀ y ∈ U, MDifferentiableAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) R y)
    (hy : act (u a) (c.param z) ∈ U) (k : ℕ) :
    letI : TopologicalSpace (Diffeos (mabuchiManifold n Y)) :=
      smoothTopology (mabuchiManifold n Y)
    Continuous u → SpatialJets k (fun b x => R (act (u b) (c.param x))) (a,z) := by
  letI : TopologicalSpace (Diffeos (mabuchiManifold n Y)) :=
    smoothTopology (mabuchiManifold n Y)
  intro hu
  let p := c.param z
  let q := act (u a) p
  let e := chartAt (Coord n) p
  let d := chartAt (Coord n) q
  let i : Coord n → Coord n := fun x => e (c.param x)
  let o : Coord n → Coord n := fun w => R (d.symm w)
  have hp : p ∈ e.source := mem_chart_source (Coord n) p
  have hq : q ∈ d.source := mem_chart_source (Coord n) q
  have hpre : ∀ᶠ w in 𝓝 z, c.param w ∈ e.source :=
    (c.hol z hz).continuousAt (e.open_source.mem_nhds hp)
  have hi : SpatialJets k (fun _ : P => i) (a,z) := by
    apply fixedHol
    filter_upwards [c.openDom.mem_nhds hz,hpre] with w hw he
    have hchart := (mdifferentiable_chart (I := 𝓘(ℂ, Coord n)) p).mdifferentiableAt he
    have hcomp : MDifferentiableAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n)
        ((fun y : Y => e y) ∘ c.param) w :=
      hchart.comp w (c.hol w hw)
    exact mdifferentiableAt_iff_differentiableAt.mp hcomp
  have hdst : act (u a) (e.symm (i z)) ∈ d.source := by
    change act (u a) (e.symm (e p)) ∈ d.source
    rw [e.left_inv hp]
    exact hq
  have hm0 := forwardCoordinates p q (u a) (i z) (e.map_source hp) hdst k
  have hm : SpatialJets k (fun b => coords p q (u b)) (a,i z) :=
    SpatialJets.reparam u (a,i z) hu.continuousAt hm0
  have hlim : coords p q (u a) (i z) = d q :=
    congrArg (fun x => d (act (u a) x)) (e.left_inv hp)
  have ho : SpatialJets k (fun _ : P => o) (a,coords p q (u a) (i z)) := by
    rw [hlim]
    apply fixedHol
    have hv : d.symm (d q) ∈ U := by
      rw [d.left_inv hq]
      exact hy
    have hv' : ∀ᶠ w in 𝓝 (d q), d.symm w ∈ U :=
      (d.symm.continuousAt (d.map_source hq)) (hU.mem_nhds hv)
    filter_upwards [d.open_target.mem_nhds (d.map_source hq),hv'] with w hw hwu
    have hchart := (mdifferentiable_chart (I := 𝓘(ℂ, Coord n)) q).symm.mdifferentiableAt hw
    have hcomp : MDifferentiableAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n)
        (R ∘ fun x => d.symm x) w :=
      (hR (d.symm w) hwu).comp w hchart
    exact mdifferentiableAt_iff_differentiableAt.mp hcomp
  have hin : ∀ᶠ t in 𝓝 (a,z), c.param t.2 ∈ e.source :=
    through (@Prod.snd P (Coord n)) (p := (a,z)) continuous_snd.continuousAt
      (R := fun w : Coord n => c.param w ∈ e.source) hpre
  have hout : ∀ᶠ t in 𝓝 (a,z), act (u t.1) (c.param t.2) ∈ d.source :=
    (patchEvaluation u a c z hz hu) (d.open_source.mem_nhds hq)
  refine ((hi.comp hm).comp ho).congr ?_
  filter_upwards [hin,hout] with t h1 h2
  change R (d.symm (d (act (u t.1) (e.symm (e (c.param t.2)))))) =
    R (act (u t.1) (c.param t.2))
  rw [e.left_inv h1,d.left_inv h2]

/-- The order k coefficient probe uses the coordinate map through order
k+1. The transition identity in `Kahler` identifies the resulting
bilinear expression with the project's parametrized pullback. -/
private theorem pullbackJets (w0 om : Forms n Y) (h : H0 w0 om)
    (a : AutZeroPoint n Y) (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) (k : ℕ) :
    letI : TopologicalSpace (Diffeos (mabuchiManifold n Y)) :=
      smoothTopology (mabuchiManifold n Y)
    SpatialJets k (fun b : AutZeroPoint n Y => (inversePullbackOnClass w0 om h b).val c)
      (a,z) := by
  letI : TopologicalSpace (Diffeos (mabuchiManifold n Y)) :=
    smoothTopology (mabuchiManifold n Y)
  have hw : Kahler om := h.2.1
  have hc := continuous_inverseParam (n := n) (Y := Y)
  change SpatialJets k (fun b : AutZeroPoint n Y =>
    pull (inverseBiholOfComponent b) om c) (a,z)
  obtain ⟨d,_,hdom,hpar⟩ := movedPatch (inverseBiholOfComponent a) c om
  let v : AutZeroPoint n Y → Coord n → Y :=
    fun b x => act (inverseParam b) (c.param x)
  have hbase : v a z ∈ d.param '' d.dom := by
    refine ⟨z,?_,?_⟩
    · rw [hdom]
      exact hz
    · exact (congrFun hpar z).trans (inverseBihol_apply a (c.param z))
  obtain ⟨R,hR⟩ := d.inverse
  have back (y : Y) (hy : y ∈ d.param '' d.dom) :
      R y ∈ d.dom ∧ d.param (R y) = y ∧
      MDifferentiableAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) R y := by
    obtain ⟨w,hw',rfl⟩ := hy
    obtain ⟨he,hd⟩ := hR w hw'
    refine ⟨?_,congrArg d.param he,hd⟩
    rw [he]
    exact hw'
  let l : AutZeroPoint n Y → Coord n → Coord n := fun b x => R (v b x)
  have hl : SpatialJets (k+1) l (a,z) :=
    patchCoordinates inverseParam a c z hz R (d.param '' d.dom) d.openImage
      (fun y hy => (back y hy).2.2) hbase (k+1) hc
  have hzD : l a z ∈ d.dom := (back _ hbase).1
  have hcoeff : SpatialJets k (fun _ : AutZeroPoint n Y => om d) (a,l a z) := by
    apply SpatialJets.fixed
    filter_upwards [d.openDom.mem_nhds hzD] with w hw'
    exact (hw.1 d).1.contDiffAt (d.openDom.mem_nhds hw')
  have hpair := (hl.lower.comp hcoeff).pair hl.diff
  have htensor := hpair.post (transport (n := n))
    (Eventually.of_forall fun _ => (transport_smooth n).contDiffAt)
  have hin : ∀ᶠ t in 𝓝 (a,z), t.2 ∈ c.dom :=
    (show ContinuousAt (@Prod.snd (AutZeroPoint n Y) (Coord n)) (a,z) from
      continuous_snd.continuousAt) (c.openDom.mem_nhds hz)
  have hout : ∀ᶠ t in 𝓝 (a,z), v t.1 t.2 ∈ d.param '' d.dom :=
    (patchEvaluation inverseParam a c z hz hc) (d.openImage.mem_nhds hbase)
  refine htensor.congr ?_
  filter_upwards [nearAgain (hin.and hout)] with t ht
  have hnow := here ht
  have hy := back (v t.1 t.2) hnow.2
  have hm : MDifferentiableAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n)
      (act (inverseParam t.1) ∘ c.param) t.2 :=
    ((inverseParam t.1).property.1 (c.param t.2)).comp t.2 (c.hol t.2 hnow.1)
  have hcomp : MDifferentiableAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n)
      (R ∘ (act (inverseParam t.1) ∘ c.param)) t.2 :=
    hy.2.2.comp t.2 hm
  have hg : DifferentiableAt ℂ (l t.1) t.2 :=
    mdifferentiableAt_iff_differentiableAt.mp hcomp
  obtain ⟨e,hF,hE,hP⟩ := movedPatch (inverseBiholOfComponent t.1) c om
  have he : ∀ᶠ w in 𝓝 t.2, e.param w = d.param (l t.1 w) := by
    filter_upwards [alongSlice ht] with w hw'
    exact ((congrFun hP w).trans (inverseBihol_apply t.1 (c.param w))).trans
      (back _ hw'.2).2.1.symm
  have heD : t.2 ∈ e.dom := by
    rw [hE]
    exact hnow.1
  have heq := hw.2 e d t.2 (l t.1) heD hy.1 hg he
  change transport (om d (l t.1 t.2),fderiv ℝ (l t.1) t.2) =
    pull (inverseBiholOfComponent t.1) om c t.2
  rw [hF]
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro w
  exact (heq u w).symm

end Component

/-- Continuity of g ↦ (g⁻¹)*ω on the smooth identity component. The
domain has the subspace topology from the smooth diffeomorphism group.
The target has the compact-open smooth topology of its patch coefficients. -/
theorem continuousInversePullback (n : ℕ) (Y : Type) [TopologicalSpace Y]
    [ChartedSpace (Coord n) Y] [IsManifold 𝓘(ℂ, Coord n) ⊤ Y]
    [T2Space Y] [SecondCountableTopology Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (w0 om : Forms n Y) (h : H0 w0 om) :
    letI : TopologicalSpace (Diffeos (mabuchiManifold n Y)) :=
      smoothTopology (mabuchiManifold n Y)
    letI : TopologicalSpace (MabuchiSpace w0) := mabuchiPatchTopology w0
    Continuous (inversePullbackOnClass w0 om h) := by
  letI : TopologicalSpace (Diffeos (mabuchiManifold n Y)) :=
    smoothTopology (mabuchiManifold n Y)
  letI : TopologicalSpace (MabuchiSpace w0) := mabuchiPatchTopology w0
  refine continuous_generateFrom_iff.mpr ?_
  rintro W ⟨c,K,r,V,hK,hsub,hV,rfl⟩
  refine compactTestOpen K hK (fun g : AutZeroPoint n Y => fun z =>
    iteratedFDeriv ℝ r ((inversePullbackOnClass w0 om h g).val c) z ∈ V) ?_
  intro a ha z hz
  have hj := (pullbackJets w0 om h a c z (hsub hz) r).iterate
  exact hj (hV.mem_nhds (ha z hz))

end ComplexFiberBundle.Geometry.Mabuchi
end
