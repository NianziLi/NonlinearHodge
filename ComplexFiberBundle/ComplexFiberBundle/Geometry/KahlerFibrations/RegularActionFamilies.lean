import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedActionSamples

noncomputable section
open Set Filter Topology TopologicalSpace ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Algebra.LieGroups.RealCenter

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]
  {ι : Type*} {L : LineAtlas n Y ι}
  {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]

local notation "C" => complexFrame G

omit [BorelSpace Y] in
private theorem readerHol (c : Patch n Y) {y : Y} (hy : y ∈ chartSet c) :
    ContMDiffAt 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) ∞ (reader c) y := by
  let e := chartAt (Coord n) y
  have hs : y ∈ e.source := mem_chart_source _ _
  let W := e.target ∩ e.symm ⁻¹' chartSet c
  have hW : IsOpen W := e.isOpen_inter_preimage_symm c.openImage
  have h : e y ∈ W := ⟨e.map_source hs,by change e.symm (e y) ∈ chartSet c; rwa [e.left_inv hs]⟩
  have d : DifferentiableOn ℂ (reader c ∘ e.symm) W := by
    intro v hv
    have de := (mdifferentiable_chart (I := 𝓘(ℂ,Coord n)) y).mdifferentiableAt_symm hv.1
    exact (mdifferentiableAt_iff_differentiableAt.mp
      ((readSpec c hv.2).2.2.comp v de)).differentiableWithinAt
  have df := (differentiableOn_contDiffOn_complex hW d).contDiffAt (hW.mem_nhds h)
  have dm : ContMDiffAt 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) ∞ (reader c ∘ e.symm) (e y) :=
    contMDiffAt_iff_contDiffAt.mpr df
  have dc : ContMDiffAt 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) ∞ e y :=
    (contMDiffOn_chart (I := 𝓘(ℂ,Coord n))).contMDiffAt (e.open_source.mem_nhds hs)
  apply (dm.comp y dc).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hs] with y' hy'
  simp only [Function.comp_apply,e.left_inv hy']

private theorem underlyingAt {E F M N : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace F N]
    {f : M → N} {x : M} (h : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ f x) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f x := by
  rw [contMDiffAt_iff] at h ⊢
  exact ⟨h.1,h.2.restrict_scalars ℝ⟩

variable {S B : Type} [TopologicalSpace S] [NormedAddCommGroup B]
  [ChartedSpace B S] [CompactSpace Y] [T2Space Y]

theorem actionFamilyHol [NormedSpace ℂ B] (A : PolarizedAction L C)
    (f : S → G.carrier) (t : S)
    (h : ∀ᶠ s in 𝓝 t, ∀ y, ContMDiffAt 𝓘(ℂ,B) 𝓘(ℂ,Coord n) ∞
      (fun a => (A.act (f a)).e y) s) :
    ContMDiffAt 𝓘(ℂ,B) 𝓘(ℂ,G.model) ∞ f t := by
  let _ : NormedSpace ℝ B := NormedSpace.restrictScalars ℝ ℂ B
  let _ : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace B S
  let j := fun s => f s * (f t)⁻¹
  have jt : j t = 1 := mul_inv_cancel _
  have hj : ∀ᶠ s in 𝓝 t, ∀ y, ContMDiffAt 𝓘(ℂ,B) 𝓘(ℂ,Coord n) ∞
      (fun a => (A.act (j a)).e y) s := by
    filter_upwards [h] with s hs y
    simp only [j,A.mul]
    exact hs _
  obtain ⟨m,c,x,r,hx,hr,dr,he⟩ := observationCoordinates A
  have near := he j t jt (hj.mono fun s hs y => (hs y).continuousAt)
  let z := observed A c x ∘ j
  have zt : z t = x := by
    funext i
    simp only [z,observed,Function.comp_apply,jt,A.one]
    exact (Classical.choose_spec (patchInverse (c i))).1 (x i) (hx i)
  have dz : ContMDiffAt 𝓘(ℂ,B) 𝓘(ℂ,Fin m → Coord n) ∞ z t := by
    apply contMDiffAt_pi_module_iff.mpr
    intro i
    have hc : (A.act (j t)).e ((c i).param (x i)) ∈ chartSet (c i) := by
      rw [jt,A.one]
      exact ⟨_,hx i,rfl⟩
    exact (readerHol (c i) hc).comp t (hj.self_of_nhds _)
  have dr' : ContMDiffAt 𝓘(ℂ,Fin m → Coord n) 𝓘(ℂ,G.model) ∞ r (z t) := by
    rw [zt]
    exact contMDiffAt_iff_contDiffAt.mpr dr
  have dp : ContMDiffAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) ∞ (complexFrame G).pt ((r ∘ z) t) := by
    rw [Function.comp_apply,zt,hr]
    exact (correctingChart G).self_of_nhds
  have d := (dp.comp t (dr'.comp t dz)).inv.mul (contMDiffAt_const (c := f t))
  apply d.congr_of_eventuallyEq
  filter_upwards [near] with s hs
  change f s = ((complexFrame G).pt (r (observed A c x (j s))))⁻¹ * f t
  rw [← hs]
  exact (inv_mul_cancel_right (f s) (f t)).symm

theorem actionFamilySmooth [NormedSpace ℝ B] (A : PolarizedAction L C)
    (f : S → G.carrier) (t : S)
    (h : ∀ᶠ s in 𝓝 t, ∀ y, ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,Coord n) ∞
      (fun a => (A.act (f a)).e y) s) :
    ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,G.model) ∞ f t := by
  let _ : IsManifold 𝓘(ℝ,G.model) ∞ G.carrier := Submersion.underlyingRealManifold
  let _ : ContMDiffMul 𝓘(ℝ,G.model) ∞ G.carrier := by
    constructor
    intro x
    have hm := contMDiff_mul 𝓘(ℂ,G.model) ∞ x
    rw [contMDiffAt_iff] at hm ⊢
    exact ⟨hm.1,hm.2.restrict_scalars ℝ⟩
  let _ : LieGroup 𝓘(ℝ,G.model) ∞ G.carrier := by
    constructor
    intro g
    exact underlyingAt (contMDiff_inv 𝓘(ℂ,G.model) ∞ g)
  let _ : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace B S
  let j := fun s => f s * (f t)⁻¹
  have jt : j t = 1 := mul_inv_cancel _
  have hj : ∀ᶠ s in 𝓝 t, ∀ y, ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,Coord n) ∞
      (fun a => (A.act (j a)).e y) s := by
    filter_upwards [h] with s hs y
    simp only [j,A.mul]
    exact hs _
  obtain ⟨m,c,x,r,hx,hr,dr,he⟩ := observationCoordinates A
  have near := he j t jt (hj.mono fun s hs y => (hs y).continuousAt)
  let z := observed A c x ∘ j
  have zt : z t = x := by
    funext i
    simp only [z,observed,Function.comp_apply,jt,A.one]
    exact (Classical.choose_spec (patchInverse (c i))).1 (x i) (hx i)
  have dz : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,Fin m → Coord n) ∞ z t := by
    apply contMDiffAt_pi_module_iff.mpr
    intro i
    have hc : (A.act (j t)).e ((c i).param (x i)) ∈ chartSet (c i) := by
      rw [jt,A.one]
      exact ⟨_,hx i,rfl⟩
    exact (underlyingAt (readerHol (c i) hc)).comp t (hj.self_of_nhds _)
  have dr' : ContMDiffAt 𝓘(ℝ,Fin m → Coord n) 𝓘(ℝ,G.model) ∞ r (z t) := by
    rw [zt]
    exact contMDiffAt_iff_contDiffAt.mpr (dr.restrict_scalars ℝ)
  have dp : ContMDiffAt 𝓘(ℝ,G.model) 𝓘(ℝ,G.model) ∞ (complexFrame G).pt ((r ∘ z) t) := by
    rw [Function.comp_apply,zt,hr]
    exact underlyingAt (correctingChart G).self_of_nhds
  have d := (dp.comp t (dr'.comp t dz)).inv.mul (contMDiffAt_const (c := f t))
  apply d.congr_of_eventuallyEq
  filter_upwards [near] with s hs
  change f s = ((complexFrame G).pt (r (observed A c x (j s))))⁻¹ * f t
  rw [← hs]
  exact (inv_mul_cancel_right (f s) (f t)).symm

section Unitary

open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima.CompactAction
open private sampleFunction selectSamples from
  ComplexFiberBundle.Geometry.KahlerFibrations.ContinuousActionSplit

variable {K J : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [Group J] [TopologicalSpace J] [IsTopologicalGroup J] [CompactSpace J] [ChartedSpace K J]
    [LieGroup 𝓘(ℝ,K) ∞ J] {ρ : K →ₗ[ℝ] holFields (Coord n) Y} {om : Forms n Y}

private theorem smoothChart (K J : Type) [NormedAddCommGroup K] [NormedSpace ℝ K] [Group J]
    [TopologicalSpace J] [IsTopologicalGroup J] [ChartedSpace K J] [LieGroup 𝓘(ℝ,K) ∞ J] :
    ContMDiffAt 𝓘(ℝ,K) 𝓘(ℝ,K) ∞ (realFrame K J).pt 0 := by
  let c := chartAt K (1 : J)
  let b := c 1
  have ht : (0 : K) + b ∈ c.target := by
    rw [zero_add]
    exact c.map_source (mem_chart_source _ _)
  have cb : ContMDiffOn 𝓘(ℝ,K) 𝓘(ℝ,K) ∞ c.symm c.target := contMDiffOn_chart_symm
  have h : ContMDiffAt 𝓘(ℝ,K) 𝓘(ℝ,K) ∞ (fun y : K => y+b) 0 :=
    contMDiffAt_iff_contDiffAt.mpr (contDiffAt_id.add contDiffAt_const)
  change ContMDiffAt 𝓘(ℝ,K) 𝓘(ℝ,K) ∞ (c.symm ∘ (fun y : K => y+b)) 0
  exact (cb.contMDiffAt (c.open_target.mem_nhds ht)).comp 0 h

omit [CompactSpace Y] in
theorem compactActionFamily [NormedSpace ℝ B] (A : CompactAction L om (realFrame K J) ρ)
    (f : S → J) (t : S)
    (h : ∀ y, ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,Coord n) ∞
      (fun a => (A.act (f a)).e y) t) : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,K) ∞ f t := by
  let : CompleteSpace K := FiniteDimensional.completeSpace ℝ K
  let j := fun s => f s * (f t)⁻¹
  have jt : j t = 1 := mul_inv_cancel _
  have hj (y) : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,Coord n) ∞ (fun a => (A.act (j a)).e y) t := by
    simp only [j,A.mul]
    exact h _
  let eval : J → Y → Y := fun a y => (A.act a).e y
  have ce : Continuous eval := continuous_pi fun y =>
    A.cont.comp (continuous_id.prodMk (continuous_const (y := y)))
  have cj : ContinuousAt j t :=
    (ce.isClosedEmbedding A.faithful).isInducing.continuousAt_iff.mpr
      (continuousAt_pi.mpr fun y => (hj y).continuousAt)
  let F := realFrame K J
  let z := F.read ∘ j
  have zt : z t = 0 := by rw [show z t = F.read (j t) from rfl,jt,F.read_one]
  have cjt : Tendsto j (𝓝 t) (𝓝 1) := by simpa only [jt] using cj.tendsto
  have tz : Tendsto z (𝓝 t) (𝓝 0) := F.read_lim.comp cjt
  obtain ⟨m,c,x,l,hx,hP,hd⟩ := selectSamples A
  let p := fun k => sampleFunction A c l (k,x)
  let e := (LinearEquiv.ofBijective (fderiv ℝ p 0).toLinearMap hd).toContinuousLinearEquiv
  have hp : ContDiffAt ℝ ∞ p 0 :=
    hP.comp (f := fun k => (k,x)) 0 (contDiffAt_id.prodMk contDiffAt_const)
  have dp : HasFDerivAt p (e : K →L[ℝ] (Fin m → ℝ)) 0 :=
    (hp.differentiableAt (by simp)).hasFDerivAt
  have hs := hp.hasStrictFDerivAt dp (by simp)
  let H := hs.toOpenPartialHomeomorph p
  have mh : (0 : K) ∈ H.source := hs.mem_toOpenPartialHomeomorph_source
  have hi : ContDiffAt ℝ ∞ H.symm (p 0) := hp.to_localInverse (f' := e) dp (by simp)
  have reg : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,Fin m → ℝ) ∞ (p ∘ z) t := by
    apply contMDiffAt_pi_module_iff.mpr
    intro i
    have hc : (A.act (j t)).e ((c i).param (x i)) ∈ chartSet (c i) := by
      rw [jt,A.one]
      exact ⟨_,hx i,rfl⟩
    have hw := (underlyingAt (readerHol (c i) hc)).comp t (hj ((c i).param (x i)))
    have hl : ContMDiffAt 𝓘(ℝ,Coord n) 𝓘(ℝ,ℝ) ∞ (l i)
        (reader (c i) ((A.act (j t)).e ((c i).param (x i)))) :=
      contMDiffAt_iff_contDiffAt.mpr (l i).contDiff.contDiffAt
    apply (hl.comp t hw).congr_of_eventuallyEq
    filter_upwards [cjt.eventually F.pt_read] with a ha
    change l i (reader (c i) ((A.act (F.pt (F.read (j a)))).e ((c i).param (x i)))) = _
    rw [ha]
    rfl
  have dh : ContMDiffAt 𝓘(ℝ,Fin m → ℝ) 𝓘(ℝ,K) ∞ H.symm ((p ∘ z) t) := by
    rw [Function.comp_apply,zt]
    exact contMDiffAt_iff_contDiffAt.mpr hi
  have dz : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,K) ∞ z t := by
    apply (dh.comp t reg).congr_of_eventuallyEq
    filter_upwards [tz.eventually (H.open_source.mem_nhds mh)] with a ha
    exact (H.left_inv ha).symm
  have df : ContMDiffAt 𝓘(ℝ,K) 𝓘(ℝ,K) ∞ F.pt (z t) := by rw [zt]; exact smoothChart K J
  apply ((df.comp t dz).mul (contMDiffAt_const (c := f t))).congr_of_eventuallyEq
  filter_upwards [cjt.eventually F.pt_read] with a ha
  change f a = F.pt (F.read (j a)) * f t
  rw [ha]
  exact (inv_mul_cancel_right (f a) (f t)).symm

end Unitary

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
