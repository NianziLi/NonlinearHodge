import Mathlib
import NonlinearBKNMorphism.Geometry.KahlerFibrations.CompactActionVelocities
import Batteries.Tactic.OpenPrivate
import NonlinearBKNMorphism.Geometry.KahlerFibrations.MatsushimaActionSplit

open Filter Set
open scoped Topology ContDiff

namespace ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima

section Banach

variable {K E F : Type*}
  [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The level set is locally the graph of the correction in the first variable. -/
private theorem transverseGraph (f : K × E → F) (x : E)
    (hf : ContDiffAt ℝ ∞ f (0,x)) (e : K ≃L[ℝ] F)
    (hd : ∀ v : K, fderiv ℝ f (0,x) (v,0) = e v) :
    ∃ (V : Set E) (s : E → K), IsOpen V ∧ x ∈ V ∧ s x = 0 ∧ ContinuousOn s V ∧
      (∀ z ∈ V, f (s z,z) = f (0,x)) ∧
      ∀ z ∈ V, ∀ᶠ k in 𝓝 (0 : K), f (k,z) = f (0,x) → k = s z := by
  let S := (ContinuousLinearEquiv.prodComm ℝ E K).toContinuousLinearMap
  let Q := e.symm.toContinuousLinearMap
  let g := Q ∘ f ∘ S
  have hg : ContDiffAt ℝ ∞ g (x,0) :=
    Q.contDiff.contDiffAt.comp _ (hf.comp (f := S) (x,0) S.contDiff.contDiffAt)
  have dg : HasFDerivAt g (Q.comp ((fderiv ℝ f (0,x)).comp S)) (x,0) :=
    Q.hasFDerivAt.comp _ ((hf.differentiableAt (by simp)).hasFDerivAt.comp
      (f := S) (x,0) S.hasFDerivAt)
  have hi : ((fderiv ℝ g (x,0)).comp (ContinuousLinearMap.inr ℝ E K)).IsInvertible := by
    rw [dg.fderiv]
    refine ⟨ContinuousLinearEquiv.refl ℝ K,ContinuousLinearMap.ext fun k => ?_⟩
    change k = e.symm (fderiv ℝ f (0,x) (k,0))
    rw [hd,e.symm_apply_apply]
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let s := hg.implicitFunction hn hi
  have h0 : s x = 0 := hg.implicitFunction_apply_self hn hi
  have hc : ContDiffAt ℝ 1 s x := (hg.contDiffAt_implicitFunction hn hi).of_le (by simp)
  have hsol : ∀ᶠ z in 𝓝 x, f (s z,z) = f (0,x) :=
    (hg.eventually_apply_implicitFunction hn hi).mono fun z hz => e.symm.injective hz
  have hgraph := hg.eventually_apply_eq_iff_implicitFunction hn hi
  rw [nhds_prod_eq] at hgraph
  have hnear : ∀ᶠ z in 𝓝 x, ContinuousAt s z ∧ f (s z,z) = f (0,x) ∧
      ∀ᶠ k in 𝓝 (0 : K), f (k,z) = f (0,x) → k = s z := by
    filter_upwards [hc.eventually (by simp),hsol,hgraph.curry] with z hz hz' hs
    exact ⟨hz.continuousAt,hz',hs.mono fun k hk h => (hk.mp (congrArg Q h)).symm⟩
  obtain ⟨V,hV,hopen,hx⟩ := mem_nhds_iff.mp hnear
  exact ⟨V,s,hopen,hx,h0,fun _ hz => (hV hz).1.continuousWithinAt,
    fun _ hz => (hV hz).2.1,fun _ hz => (hV hz).2.2⟩

/-- At every nearby point already on the level set the zero correction is
locally unique. -/
theorem transverseIFT (f : K × E → F) (x : E)
    (hf : ContDiffAt ℝ ∞ f (0,x)) (e : K ≃L[ℝ] F)
    (hd : ∀ v : K, fderiv ℝ f (0,x) (v,0) = e v) :
    ∃ (V : Set E) (s : E → K), IsOpen V ∧ x ∈ V ∧ s x = 0 ∧ ContinuousOn s V ∧
      (∀ z ∈ V, f (s z,z) = f (0,x)) ∧
      ∀ z ∈ V, f (0,z) = f (0,x) → ∀ᶠ k in 𝓝 (0 : K), f (k,z) = f (0,x) → k = 0 := by
  obtain ⟨V,s,ho,hx,h0,hc,hsol,huniq⟩ := transverseGraph f x hf e hd
  refine ⟨V,s,ho,hx,h0,hc,hsol,?_⟩
  intro z hz h
  have hs : 0 = s z := (huniq z hz).self_of_nhds h
  exact (huniq z hz).mono fun _ hk he => (hk he).trans hs.symm

end Banach

/-- Finite-dimensional formulation using the derivative of the sample map
with the second argument fixed. -/
theorem implicitSamples {K E R : Type*}
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]
    (F : K × E → R) (x : E) (h : ContDiffAt ℝ ∞ F (0,x))
    (hb : Function.Bijective (fderiv ℝ (fun k => F (k,x)) 0)) :
    ∃ (V : Set E) (r : E → K), IsOpen V ∧ x ∈ V ∧ r x = 0 ∧ ContinuousOn r V ∧
      (∀ z ∈ V, F (r z,z) = F (0,x)) ∧
      ∀ z ∈ V, ∀ᶠ k in 𝓝 (0 : K), F (k,z) = F (0,x) → k = r z := by
  let _ := FiniteDimensional.completeSpace ℝ K
  let _ := FiniteDimensional.completeSpace ℝ E
  let d := fderiv ℝ (fun k => F (k,x)) 0
  let e := (LinearEquiv.ofBijective d.toLinearMap hb).toContinuousLinearEquiv
  have hi : HasFDerivAt (fun k : K => (k,x)) (ContinuousLinearMap.inl ℝ K E) 0 :=
    (hasFDerivAt_id (𝕜 := ℝ) 0).prodMk (hasFDerivAt_const x 0)
  have he : d = (fderiv ℝ F (0,x)).comp (ContinuousLinearMap.inl ℝ K E) :=
    ((h.differentiableAt (by simp)).hasFDerivAt.comp (f := fun k => (k,x)) 0 hi).fderiv
  exact transverseGraph F x h e fun v => congrArg (fun L : K →L[ℝ] R => L v) he.symm

end ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima

noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6


open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Algebra.LieGroups.RealCenter

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y]
  {ι : Type*} {L : LineAtlas n Y ι} {om : Forms n Y}
  {K J : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [Group J] [TopologicalSpace J]

open private chooseTests from NonlinearBKNMorphism.Geometry.KahlerFibrations.CompactActionVelocities

namespace CompactAction

variable {C : Frame J K} {rhoK : K →ₗ[ℝ] holFields (Coord n) Y}
    [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [FiniteDimensional ℝ K]

/-- Finite point evaluations followed by real covectors. The second
argument records the varying positions in the selected patches. -/
private def sampleFunction (A : CompactAction L om C rhoK)
    {m : ℕ} (c : Fin m → Patch n Y) (l : Fin m → Coord n →L[ℝ] ℝ)
    (p : K × (Fin m → Coord n)) (j : Fin m) : ℝ :=
  l j (reader (c j) ((A.act (C.pt p.1)).e ((c j).param (p.2 j))))

/-- The immersion property gives a finite family of scalar tests with
invertible derivative in the action variable, including dimension zero. -/
private theorem selectSamples (A : CompactAction L om C rhoK) :
    ∃ (m : ℕ) (c : Fin m → Patch n Y) (x : Fin m → Coord n)
        (l : Fin m → Coord n →L[ℝ] ℝ),
      (∀ j, x j ∈ (c j).dom) ∧ ContDiffAt ℝ ∞ (A.sampleFunction c l) (0,x) ∧
      Function.Bijective (fderiv ℝ (fun k => A.sampleFunction c l (k,x)) 0) := by
  let Q := Σ c : Patch n Y, c.dom
  let P : Q → K → Coord n := fun q k => reader q.1 ((A.act (C.pt k)).e (q.1.param q.2.val))
  let B := Q × (Coord n →L[ℝ] ℝ)
  let D : B → Module.Dual ℝ K :=
    fun b => (b.2.comp (fderiv ℝ (P b.1) 0)).toLinearMap
  have sep : ∀ v : K, (∀ b, D b v = 0) → v = 0 := by
    intro v hv
    apply A.immersion
    rw [map_zero]
    apply patch_ext
    intro c x hx
    rw [← A.tangent c x hx v]
    let q : Q := ⟨c,x,hx⟩
    obtain ⟨f,_,hf⟩ := exists_dual_vector'' ℝ (fderiv ℝ (P q) 0 v)
    refine (norm_eq_zero.mp (hf.symm.trans (hv (q,f)))).trans ?_
    unfold patchField
    exact (map_zero _).symm
  obtain ⟨m,t,hb⟩ := chooseTests (Module.finrank ℝ K) K le_rfl D sep
  let e : K ≃L[ℝ] (Fin m → ℝ) :=
    (LinearEquiv.ofBijective (LinearMap.pi (fun j => D (t j))) hb).toContinuousLinearEquiv
  let c := fun j => (t j).1.1
  let x := fun j => (t j).1.2.val
  let l := fun j => (t j).2
  have hx (j) : x j ∈ (c j).dom := (t j).1.2.property
  let F := A.sampleFunction c l
  have hreg (j) : ContDiffAt ℝ ∞ (fun p : K × Coord n =>
      reader (c j) ((A.act (C.pt p.1)).e ((c j).param p.2))) (0,x j) :=
    A.regular (c j) (c j) (x j) (hx j) ⟨x j,hx j,rfl⟩
  have hF : ContDiffAt ℝ ∞ F (0,x) := by
    apply contDiffAt_pi.mpr
    intro j
    have hi : ContDiffAt ℝ ∞ (fun p : K × (Fin m → Coord n) => (p.1,p.2 j)) (0,x) :=
      contDiffAt_fst.prodMk ((contDiffAt_apply ℝ (fun _ : Fin m => Coord n) j x).comp
        (f := Prod.snd) (0,x) contDiffAt_snd)
    exact (l j).contDiff.contDiffAt.comp _ ((hreg j).comp
      (f := fun p : K × (Fin m → Coord n) => (p.1,p.2 j)) (0,x) hi)
  have hd : HasFDerivAt (fun k => F (k,x)) e.toContinuousLinearMap 0 := by
    have hp (j : Fin m) : ContDiffAt ℝ ∞ (P (t j).1) 0 :=
      (hreg j).comp (f := fun k => (k,x j)) (0:K) (contDiffAt_id.prodMk contDiffAt_const)
    have hd' : ∀ j : Fin m, HasFDerivAt ((l j) ∘ P (t j).1)
        ((l j).comp (fderiv ℝ (P (t j).1) 0)) 0 :=
      fun j => (l j).hasFDerivAt.comp 0 (((hp j).differentiableAt (by simp)).hasFDerivAt)
    exact hasFDerivAt_pi.mpr hd'
  refine ⟨m,c,x,l,hx,hF,?_⟩
  change Function.Bijective (fderiv ℝ (fun k => F (k,x)) 0)
  rw [hd.fderiv]
  exact e.bijective

/-- A local slice for the pointwise topology on maps. A finite collection
of coordinate measurements fixes the slice. The correcting group parameter
varies continuously and is locally unique along the slice. -/
theorem transversal (A : CompactAction L om C rhoK) :
    ∃ (U : Set (Y → Y)) (s : (Y → Y) → K) (S : Set (Y → Y)),
      IsOpen U ∧ id ∈ U ∧ s id = 0 ∧ ContinuousOn s U ∧
      (∀ g ∈ U, (fun y => (A.act (C.pt (s g))).e (g y)) ∈ S) ∧
      ∀ g ∈ U ∩ S, ∀ᶠ k in 𝓝 (0:K),
        (fun y => (A.act (C.pt k)).e (g y)) ∈ S → k = 0 := by
  obtain ⟨m,c,x,l,hx,hF,hd⟩ := selectSamples A
  let F := A.sampleFunction c l
  obtain ⟨V,r,ho,hxV,h0,hc,hsol,huniq⟩ := implicitSamples F x hF hd
  let y := fun j => (c j).param (x j)
  let z : (Y → Y) → Fin m → Coord n := fun g j => reader (c j) (g (y j))
  let W : Set (Y → Y) := ⋂ j, {g | g (y j) ∈ chartSet (c j)}
  have hW : IsOpen W := isOpen_iInter_of_finite fun j =>
    (c j).openImage.preimage (continuous_apply (y j))
  have hmem (g) (hg : g ∈ W) (j) : g (y j) ∈ chartSet (c j) := mem_iInter.mp hg j
  have hz : ContinuousOn z W := by
    intro g hg
    exact continuousWithinAt_pi.mpr fun j =>
      ((readSpec (c j) (hmem g hg j)).2.2.continuousAt.comp
        (f := fun p : Y → Y => p (y j)) (continuous_apply (y j)).continuousAt).continuousWithinAt
  have hid : id ∈ W := mem_iInter.mpr fun j => ⟨x j,hx j,rfl⟩
  have he : z id = x := funext fun j =>
    (Classical.choose_spec (patchInverse (c j))).1 (x j) (hx j)
  let U := W ∩ z ⁻¹' V
  let s := r ∘ z
  let S := {g : Y → Y | (fun j => l j (z g j)) = F (0,x)}
  have test (g) (hg : g ∈ W) (k : K) :
      (fun y => (A.act (C.pt k)).e (g y)) ∈ S ↔ F (k,z g) = F (0,x) := by
    have eq : (fun j => l j (z (fun a => (A.act (C.pt k)).e (g a)) j)) = F (k,z g) := by
      funext j
      change l j (reader (c j) ((A.act (C.pt k)).e (g (y j)))) =
        l j (reader (c j) ((A.act (C.pt k)).e ((c j).param (z g j))))
      rw [show (c j).param (z g j) = g (y j) from (readSpec (c j) (hmem g hg j)).2.1]
    change ((fun j => l j (z (fun a => (A.act (C.pt k)).e (g a)) j)) = F (0,x)) ↔ _
    rw [eq]
  refine ⟨U,s,S,hz.isOpen_inter_preimage hW ho,⟨hid,show z id ∈ V by rwa [he]⟩,
    (congrArg r he).trans h0,hc.comp (hz.mono inter_subset_left) (fun _ h => h.2),?_,?_⟩
  · intro g hg
    exact (test g hg.1 (s g)).mpr (hsol (z g) hg.2)
  · intro g hg
    have hgi : (fun a => (A.act (C.pt 0)).e (g a)) = g :=
      funext fun a => by rw [C.pt_zero,A.one]
    have h₁ : F (0,z g) = F (0,x) := (test g hg.1.1 0).mp (hgi.symm ▸ hg.2)
    have h₂ : 0 = r (z g) := (huniq (z g) hg.1.2).self_of_nhds h₁
    exact (huniq (z g) hg.1.2).mono fun k hk hs =>
      (hk ((test g hg.1.1 k).mp hs)).trans h₂.symm

end CompactAction

end ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
end

noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Algebra.LieGroups.RealCenter


open TopologicalSpace

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y]
  {ι : Type*} {L : LineAtlas n Y ι} {om : Forms n Y}
  {K J : Type} [NormedAddCommGroup K] [NormedSpace ℝ K]
  [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
  {C : Frame J K} {ρ : K →ₗ[ℝ] holFields (Coord n) Y}
  (A : CompactAction L om C ρ)
local notation "I₀" => Icc (0:ℝ) 1
namespace CompactAction

/-- Restricting a pointwise continuous path to the transverse set
leaves at most countably many possible group elements. -/
theorem countable_slice [SecondCountableTopology J] {U S : Set (Y → Y)}
    (hdis : ∀ g ∈ U ∩ S, ∀ᶠ k in 𝓝 (0:K), (fun y => (A.act (C.pt k)).e (g y)) ∈ S → k = 0) :
    {j : J | (fun y => (A.act j).e y) ∈ U ∩ S}.Countable := by
  let B := {j : J | (fun y => (A.act j).e y) ∈ U ∩ S}
  apply (HereditarilyLindelofSpace.isLindelof B).countable_of_isDiscrete
  apply IsDiscrete.of_nhdsWithin
  intro j hj
  have hm : Tendsto (fun q => q * j⁻¹) (𝓝 j) (𝓝 1) := by
    simpa using (continuous_id.mul continuous_const).tendsto j (f := fun q => q*j⁻¹)
  have h := (C.read_lim.comp hm).eventually (hdis _ hj)
  have he : ∀ᶠ q in 𝓝[B] j, q = j := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [h,hm.eventually C.pt_read] with q hq hp hqB
    have hp' : C.pt (C.read (q*j⁻¹)) = q*j⁻¹ := hp
    have hz : C.read (q*j⁻¹) = 0 := by
      apply hq
      change (fun y => (A.act (C.pt (C.read (q*j⁻¹)))).e ((A.act j).e y)) ∈ S
      rw [hp']
      simp only [← A.mul,inv_mul_cancel_right]
      exact hqB.2
    rw [hz,C.pt_zero] at hp'
    exact mul_inv_eq_one.mp hp'.symm
  intro s hs
  exact he.mono fun q hq => hq.symm ▸ (show j ∈ s from hs)

variable [SecondCountableTopology J] [CompactSpace Y] [T2Space Y]

/-- Finite transverse observation charts imply local lifting of
continuous paths. The countable slice argument handles nonclosed
and noncompact images without assuming properness. -/
theorem continuous_from_slice
    (hpt : ∀ᶠ k in 𝓝 (0:K), ContinuousAt C.pt k)
    (ht : ∃ (U : Set (Y → Y)) (s : (Y → Y) → K) (S : Set (Y → Y)),
      IsOpen U ∧ id ∈ U ∧ s id = 0 ∧ ContinuousOn s U ∧
      (∀ g ∈ U, (fun y => (A.act (C.pt (s g))).e (g y)) ∈ S) ∧
      ∀ g ∈ U ∩ S, ∀ᶠ k in 𝓝 (0:K), (fun y => (A.act (C.pt k)).e (g y)) ∈ S → k = 0)
    (j : ℝ → J) (hj : j 0 = 1)
    (hc : ∀ y, ContinuousOn (fun t => (A.act (j t)).e y) I₀) :
    Tendsto j (𝓝[I₀] 0) (𝓝 1) := by
  obtain ⟨U,s,S,hU,hu,hs,cs,hsS,hdis⟩ := ht
  let F := fun (j : J) (y : Y) => (A.act j).e y
  let x := F ∘ j
  let k := C.pt ∘ s ∘ x
  let z := fun t => k t * j t
  have h0 : (0:ℝ) ∈ I₀ := left_mem_Icc.mpr zero_le_one
  have x0 : x 0 = id := by funext y; simp [x,F,hj,A.one]
  have k0 : k 0 = 1 := by simp [k,x0,hs,C.pt_zero]
  have z0 : z 0 = 1 := by simp [z,k0,hj]
  have cx : ContinuousOn x I₀ := continuousOn_pi.mpr hc
  have hx0 : x 0 ∈ U := x0.symm ▸ hu
  have st : Tendsto (s ∘ x) (𝓝[I₀] 0) (𝓝 0) := by
    have h1 := (cs.continuousAt (hU.mem_nhds hx0)).comp_continuousWithinAt (cx _ h0)
    simpa only [Function.comp_apply,x0,hs] using h1.tendsto
  have kt : Tendsto k (𝓝[I₀] 0) (𝓝 1) := C.pt_lim.comp st
  have obs (t : ℝ) (ht : t ∈ I₀) (hk : ContinuousWithinAt k I₀ t) :
      ContinuousWithinAt (F ∘ z) I₀ t := by
    apply continuousWithinAt_pi.mpr
    intro y
    have eq : (fun u => (F ∘ z) u y) =
        (fun p : J × Y => (A.act p.1).e p.2) ∘ (fun u => (k u,(A.act (j u)).e y)) :=
      funext fun u => A.mul _ _ _
    rw [eq]
    exact A.cont.continuousAt.comp_continuousWithinAt (hk.prodMk (hc y t ht))
  have hz0 : (F ∘ z) 0 ∈ U := by simpa only [Function.comp_apply,z0,show F 1 = id from funext A.one]
    using hu
  have cz0 := obs 0 h0 (by unfold ContinuousWithinAt; rw [k0];exact kt)
  have near : ∀ᶠ t in 𝓝[I₀] 0, t ∈ I₀ ∧ (F ∘ z) t ∈ U ∩ S ∧ ContinuousWithinAt (F ∘ z) I₀ t := by
    filter_upwards [eventually_mem_nhdsWithin,cz0.tendsto.eventually (hU.eventually_mem hz0),
      (cx _ h0).tendsto.eventually (hU.eventually_mem hx0),st.eventually hpt]
      with t ht htz htx htk
    have cs' := (cs.continuousAt (hU.mem_nhds htx)).comp_continuousWithinAt (cx _ ht)
    refine ⟨ht,⟨htz,?_⟩,obs _ ht (htk.comp_continuousWithinAt cs')⟩
    have e : (F ∘ z) t = (fun y => (A.act (C.pt (s (x t)))).e (x t y)) := funext (A.mul _ _)
    rw [e]
    exact hsS _ htx
  rw [nhdsWithin_Icc_eq_nhdsGE zero_lt_one] at near
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp near
  have hb0 : 0 < b := hb
  let D := Ico (0:ℝ) b
  have huD : D ⊆ I₀ := fun t ht => (hb' ht).1
  have cD : ContinuousOn (F ∘ z) D := fun t ht => (hb' ht).2.2.mono huD
  have sub : (F ∘ z) '' D ⊆ F '' {j | F j ∈ U ∩ S} := by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨z t,(hb' ht).2.1,rfl⟩
  have he := ((A.countable_slice hdis).image F).isTotallyDisconnected _
    sub (isPreconnected_Ico.image (F ∘ z) cD)
  have hz (t : ℝ) (ht : t ∈ D) : z t = 1 := by
    apply A.faithful
    have hd : (0:ℝ) ∈ D := ⟨le_rfl,hb0⟩
    exact (he (mem_image_of_mem _ ht) (mem_image_of_mem _ hd)).trans (congrArg F z0)
  have hk : Tendsto (fun t => (k t)⁻¹) (𝓝[I₀] 0) (𝓝 1) := by simpa using kt.inv
  apply hk.congr'
  rw [nhdsWithin_Icc_eq_nhdsGE zero_lt_one]
  filter_upwards [Ico_mem_nhdsGE hb0] with t ht
  exact inv_eq_of_mul_eq_one_right (hz t ht)

omit [SecondCountableTopology J] in
theorem real_pt_continuous [ChartedSpace K J] [LieGroup 𝓘(ℝ,K) ∞ J] :
    ∀ᶠ k in 𝓝 (0:K), ContinuousAt (realFrame K J).pt k := by
  let c := chartAt K (1 : J)
  have hb : c 1 ∈ c.target := c.map_source (mem_chart_source K 1)
  have ht : Tendsto (fun k => k + c 1) (𝓝 0) (𝓝 (c 1)) := by
    simpa using (continuous_id.add continuous_const).tendsto (0 : K)
      (f := fun k => k + c 1)
  filter_upwards [ht.eventually (c.open_target.eventually_mem hb)] with k hk
  exact (c.continuousAt_symm hk).comp (f := fun k => k + c 1)
    (continuousAt_id.add continuousAt_const)

end CompactAction
end ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
end

noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6


open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Algebra.LieGroups.RealCenter

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y]
  {ι : Type*} {L : LineAtlas n Y ι} {om : Forms n Y}
  {K J : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [Group J] [TopologicalSpace J]


local notation "I₀" => Icc (0:ℝ) 1

section
variable {C : Frame J K} {rhoK : K →ₗ[ℝ] holFields (Coord n) Y} (A : CompactAction L om C rhoK)

namespace CompactAction

private def observeAction (c : Patch n Y) (x : (Coord n)) (z : K) := reader c ((A.act (C.pt z)).e (c.param x))

private lemma smooth_observeAction (c : Patch n Y) (x : (Coord n)) (hx : x ∈ c.dom) :
    ContDiffAt ℝ ∞ (A.observeAction c x) 0 :=
  (A.regular c c x hx ⟨x,hx,rfl⟩).comp (f := fun z => (z,x)) (0:K)
    (contDiffAt_id.prodMk contDiffAt_const)

variable [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]
    [FiniteDimensional ℝ K]

section Evaluation



omit [CompactSpace Y] [T2Space Y] in
include A in
theorem recoverContinuous (recover : ∀ (j : ℝ → J), j 0 = 1 →
      (∀ y, ContinuousOn (fun t => (A.act (j t)).e y) I₀) → Tendsto j (𝓝[I₀] 0) (𝓝 1))
    {b : ℝ → Bihol n Y} (b0 : ∀ y, (b 0).e y = y)
    (bc : ∀ y, ContinuousOn (fun t => (b t).e y) I₀)
    (bs : ∀ t ∈ I₀, Stabilizes L om (b t)) (V : Patch n Y → (Coord n) → (Coord n))
    (bv : ∀ c : Patch n Y, ∀ x ∈ c.dom, HasDerivWithinAt
      (fun t => reader c ((b t).e (c.param x))) (V c x) I₀ 0) :
    ∃ u : K, ∀ c : Patch n Y, ∀ x ∈ c.dom, patchField (rhoK u) c x = V c x := by
  classical
  let j (t : ℝ) := if h : t ∈ I₀ then ((A.image _).mp (bs t h)).choose else 1
  have ev (t) (h : t ∈ I₀) (y) : (A.act (j t)).e y = (b t).e y := by
    unfold j
    rw [dite_eq_left h]
    exact ((A.image _).mp (bs t h)).choose_spec y
  have h0 : (0:ℝ) ∈ I₀ := ⟨le_rfl,zero_le_one⟩
  have jo : j 0 = 1 :=
    A.faithful (funext fun y => (ev 0 h0 y).trans ((b0 y).trans (A.one y).symm))
  have jt : Tendsto j (𝓝[I₀] 0) (𝓝 1) :=
    recover j jo (fun y => (bc y).congr fun t h => ev t h y)
  let z := C.read ∘ j
  have z0 : z 0 = 0 := by simp only [z,Function.comp_apply,jo,C.read_one]
  have zt : Tendsto z (𝓝[I₀] 0) (𝓝 0) := C.read_lim.comp jt
  have hv (c : Patch n Y) (x : (Coord n)) (hx : x ∈ c.dom) :
      HasDerivWithinAt (A.observeAction c x ∘ z) (V c x) I₀ 0 := by
    refine (bv c x hx).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [eventually_mem_nhdsWithin,jt.eventually C.pt_read] with t ht hj
      change reader c ((A.act (C.pt (C.read (j t)))).e (c.param x)) = _
      rw [hj,ev t ht]
    · rw [Function.comp_apply,z0,observeAction,C.pt_zero,← jo,ev _ h0]
  let P : (Σ c : Patch n Y, c.dom) → K → (Coord n) := fun q => A.observeAction q.1 q.2.val
  have sep (u) (h : ∀ q, fderiv ℝ (P q) 0 u = 0) : u = 0 := by
    apply A.immersion
    rw [map_zero]
    apply patch_ext
    intro c x hx
    rw [← A.tangent c x hx u]
    refine (h ⟨c,x,hx⟩).trans ?_
    unfold patchField
    exact (map_zero _).symm
  have dz := derivative_of_samples P (fun q => A.smooth_observeAction q.1 q.2.val q.2.property)
    sep z0 zt (fun q => (hv q.1 q.2.val q.2.property).differentiableWithinAt)
  refine ⟨derivWithin z I₀ 0,?_⟩
  intro c x hx
  have hg : HasFDerivAt (A.observeAction c x) (fderiv ℝ (A.observeAction c x) 0) (z 0) := by
    rw [z0]
    exact ((A.smooth_observeAction c x hx).differentiableAt (by simp)).hasFDerivAt
  rw [← A.tangent c x hx]
  exact (uniqueDiffOn_Icc zero_lt_one 0 h0).eq_deriv _
    (hg.comp_hasDerivWithinAt 0 dz.hasDerivWithinAt) (hv c x hx)

end Evaluation
end CompactAction
end

/-- For the splitting, the full time-dependent solution of the
transport equation is used only through its initial right derivative. -/
def ContinuousTransport (L : LineAtlas n Y ι) (om : Forms n Y) (g : ℝ → Bihol n Y) : Prop :=
  ∃ (a : ℝ → Bihol n Y) (W : holFields (Coord n) Y),
    (∀ y, (a 0).e y = y) ∧ (∀ y, ContinuousOn (fun t => (a t).e y) I₀) ∧
    (∀ t ∈ I₀, pull (a t) (pull (g t) om) = pull (g 0) om ∧ ∃ B, HolLift L (a t) B) ∧
    Infinitesimal L (pull (g 0) om) W ∧
    ∀ c : Patch n Y, ∀ x ∈ c.dom,
      HasDerivWithinAt (fun t => reader c ((a t).e (c.param x)))
        (Complex.I • patchField W c x) I₀ 0

open private pull_identity from NonlinearBKNMorphism.Geometry.KahlerFibrations.MatsushimaActionSplit
open private pull_composition from NonlinearBKNMorphism.Geometry.KahlerFibrations.MatsushimaActionSplit
open private orbit_velocity from NonlinearBKNMorphism.Geometry.KahlerFibrations.MatsushimaActionSplit

variable {g : ℝ → Bihol n Y} {Z : holFields (Coord n) Y}
variable {C : Frame J K} {rhoK : K →ₗ[ℝ] holFields (Coord n) Y}
    [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]
    [FiniteDimensional ℝ K] [IsTopologicalGroup J]

omit [CompactSpace Y] [T2Space Y] [IsTopologicalGroup J] in
/-- Apply the compact action criterion to the curve g(t) a(t).
Only the right derivative of a at zero is required. -/
theorem velocity_continuous_decomposition (A : CompactAction L om C rhoK)
    (recover : ∀ (j : ℝ → J), j 0 = 1 →
      (∀ y, ContinuousOn (fun t => (A.act (j t)).e y) I₀) → Tendsto j (𝓝[I₀] 0) (𝓝 1))
    (hg : Orbit L g Z) (hgc : ContinuousOn (fun p : ℝ × Y => (g p.1).e p.2) (I₀ ×ˢ univ))
    (ht : ContinuousTransport L om g) :
    ∃ u v : K, rhoK u + Complex.I • rhoK v = Z := by
  obtain ⟨a,W,ha,ca,ht,hW,hw⟩ := ht
  have ho : pull (g 0) om = om := pull_identity hg.zero
  rw [ho] at hW
  obtain ⟨F,hF,hk⟩ := hW
  obtain ⟨v,hv'⟩ := A.recoverContinuous recover (b := F.φ) F.zero
    (fun y => (F.continuous_curve y).continuousOn)
    (fun t _ => hk t) F.W (fun c _ hx => (motion_derivative F c hx).hasDerivWithinAt)
  have hv : rhoK v = W := patch_ext fun c x hx => (hv' c x hx).trans (hF c x hx)
  let p := fun t => composition (g t) (a t)
  have hz (y) : (p 0).e y = y := (hg.zero _).trans (ha _)
  have hc (y) : ContinuousOn (fun t => (p t).e y) I₀ :=
    hgc.comp (f := fun t => (t,(a t).e y)) (continuousOn_id.prodMk (ca y))
      (fun _ ht => ⟨ht,mem_univ _⟩)
  have hs (t) (t' : t ∈ I₀) : Stabilizes L om (p t) := by
    obtain ⟨_,hg'⟩ := hg.lift t t'
    obtain ⟨hk,_,ha'⟩ := ht t t'
    exact ⟨(pull_composition (g t) (a t)).trans (hk.trans ho),compose_lifts hg' ha'⟩
  obtain ⟨u,hu⟩ := A.recoverContinuous recover hz hc hs _ (orbit_velocity hg ha (fun y => ca y 0 ⟨le_rfl,zero_le_one⟩) hw)
  refine ⟨u,-v,patch_ext ?_⟩
  intro c x hx
  rw [patch_add,hu c x hx,patch_csmul,map_neg,hv]
  have hn : patchField (-W) c x = -patchField W c x := by
    unfold patchField
    exact map_neg _ _
  rw [hn,smul_neg,add_neg_cancel_right]

open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426

/-- The infinitesimal action on a compact polarized manifold splits
into the compact directions and their imaginary multiples whenever
the orbit paths admit cscK transport with imaginary initial velocity. -/
theorem action_split_continuous {G : ComplexManifold.{0}} [Group G.carrier] [ChartedSpace K J]
    {C : Frame J K} (ho : Kahler om) (hL : InChernClass L om)
    (hom : J →* G.carrier) (ρ : G.model →ₗ[ℂ] holFields (Coord n) Y)
    (inj : Function.Injective ρ)
    (A : CompactAction L om C ((ρ.restrictScalars ℝ).comp
      (tangentD ℝ K G.model (fun j => hom j) 1).toLinearMap))
    (recover : ∀ (j : ℝ → J), j 0 = 1 →
      (∀ y, ContinuousOn (fun t => (A.act (j t)).e y) I₀) → Tendsto j (𝓝[I₀] 0) (𝓝 1))
    (tr : ∀ v, ∃ g : ℝ → Bihol n Y, Orbit L g (ρ v) ∧
      ContinuousOn (fun p : ℝ × Y => (g p.1).e p.2) (I₀ ×ˢ univ) ∧ ContinuousTransport L om g) :
    Function.Bijective (fun z : K × K =>
      tangentD ℝ K G.model (fun j => hom j) 1 z.1 +
      Complex.I • tangentD ℝ K G.model (fun j => hom j) 1 z.2) := by
  let d := tangentD ℝ K G.model (fun j => hom j) 1
  let r := (ρ.restrictScalars ℝ).comp d.toLinearMap
  have mem (u) : r u ∈ hamiltonians om :=
    (mem_hamiltonians _).mpr ((infinitesimal_iff ho hL _).mp (A.generated u))
  have eq (u v : K) (he : r u + Complex.I • r v = 0) : u = 0 ∧ v = 0 := by
    have hv : r v = 0 := totally_real ho (mem v) (by
      rw [show Complex.I • r v = -r u from eq_neg_of_add_eq_zero_right he]
      exact (hamiltonians om).neg_mem (mem u))
    rw [hv,smul_zero,add_zero] at he
    exact ⟨A.immersion (he.trans (map_zero r).symm),A.immersion (hv.trans (map_zero r).symm)⟩
  constructor
  · intro x y h
    have hρ := congrArg ρ h
    simp only [map_add,map_smul] at hρ
    change r x.1 + Complex.I • r x.2 = r y.1 + Complex.I • r y.2 at hρ
    have hx : r (x.1-y.1) + Complex.I • r (x.2-y.2) = 0 := by
      rw [map_sub,map_sub,smul_sub]
      calc
        _ = (r x.1 + Complex.I • r x.2) - (r y.1 + Complex.I • r y.2) := by abel
        _ = 0 := sub_eq_zero.mpr hρ
    obtain ⟨h₁,h₂⟩ := eq _ _ hx
    exact Prod.ext (sub_eq_zero.mp h₁) (sub_eq_zero.mp h₂)
  · intro v
    obtain ⟨g,hg,hgc,ht⟩ := tr v
    obtain ⟨x,y,hxy⟩ := velocity_continuous_decomposition A recover hg hgc ht
    refine ⟨(x,y),inj ?_⟩
    rw [map_add,map_smul]
    exact hxy

end ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
end
