import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedActionRestriction
import ComplexFiberBundle.Geometry.KahlerFibrations.ContinuousActionSplit
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter Topology TopologicalSpace ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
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

private theorem correctPoints {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (f : E × F → F) (x : F) (hf : ContDiffAt ℂ ∞ f (0,x)) (h0 : f (0,x) = x)
    (hd : Function.Injective (fderiv ℂ (fun k => f (k,x)) 0)) :
    ∃ (p : F →L[ℂ] E) (r : F → E), r x = 0 ∧ ContDiffAt ℂ ∞ r x ∧
      ∀ᶠ z in 𝓝 x, ContinuousAt r z ∧ p (f (r z,z)) = p x ∧
        ∀ᶠ k in 𝓝 0, p (f (k,z)) = p x → k = r z := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  let D := fderiv ℂ (fun k => f (k,x)) 0
  obtain ⟨q,hq⟩ := D.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hd)
  let p := q.toContinuousLinearMap
  have hi : HasFDerivAt (fun k : E => (k,x)) (ContinuousLinearMap.inl ℂ E F) 0 :=
    (hasFDerivAt_id (𝕜 := ℂ) 0).prodMk (hasFDerivAt_const x 0)
  have he : D = (fderiv ℂ f (0,x)).comp (ContinuousLinearMap.inl ℂ E F) :=
    ((hf.differentiableAt (by simp)).hasFDerivAt.comp (f := fun k => (k,x)) 0 hi).fderiv
  let S := (ContinuousLinearEquiv.prodComm ℂ F E).toContinuousLinearMap
  let g := p ∘ f ∘ S
  have hg : ContDiffAt ℂ ∞ g (x,0) :=
    p.contDiff.contDiffAt.comp _ (hf.comp (f := S) (x,0) S.contDiff.contDiffAt)
  have dg : HasFDerivAt g (p.comp ((fderiv ℂ f (0,x)).comp S)) (x,0) :=
    p.hasFDerivAt.comp _ ((hf.differentiableAt (by simp)).hasFDerivAt.comp
      (f := S) (x,0) S.hasFDerivAt)
  have iv : ((fderiv ℂ g (x,0)).comp (ContinuousLinearMap.inr ℂ F E)).IsInvertible := by
    rw [dg.fderiv]
    refine ⟨ContinuousLinearEquiv.refl ℂ E,ContinuousLinearMap.ext fun k => ?_⟩
    have h : p (D k) = k := LinearMap.congr_fun hq k
    rw [he] at h
    exact h.symm
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let r := hg.implicitFunction hn iv
  have hreg : ContDiffAt ℂ ∞ r x := hg.contDiffAt_implicitFunction hn iv
  have hc : ContDiffAt ℂ 1 r x := hreg.of_le (by simp)
  have hs : ∀ᶠ z in 𝓝 x, p (f (r z,z)) = p x := by
    filter_upwards [hg.eventually_apply_implicitFunction hn iv] with z hz
    exact hz.trans (congrArg p h0)
  have hu := hg.eventually_apply_eq_iff_implicitFunction hn iv
  rw [nhds_prod_eq] at hu
  refine ⟨p,r,hg.implicitFunction_apply_self hn iv,hreg,?_⟩
  filter_upwards [hc.eventually (by simp),hs,hu.curry] with z hz hz' hz''
  exact ⟨hz.continuousAt,hz',hz''.mono fun k hk h => (hk.mp (h.trans (congrArg p h0).symm)).symm⟩

open private chooseTests from ComplexFiberBundle.Geometry.KahlerFibrations.CompactActionVelocities

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]
  {ι : Type*} {L : LineAtlas n Y ι}
  {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]

local notation "C" => complexFrame G

private def measurements (A : PolarizedAction L C) {m : ℕ} (c : Fin m → Patch n Y)
    (p : G.model × (Fin m → Coord n)) (j : Fin m) := A.eval (c j) (p.1,p.2 j)

private theorem samples (A : PolarizedAction L C) :
    ∃ (m : ℕ) (c : Fin m → Patch n Y) (x : Fin m → Coord n),
      (∀ j, x j ∈ (c j).dom) ∧ ContDiffAt ℂ ∞ (measurements A c) (0,x) ∧
      Function.Injective (fderiv ℂ (fun k => measurements A c (k,x)) 0) := by
  let : FiniteDimensional ℝ G.model := FiniteDimensional.trans ℝ ℂ G.model
  let Q := Σ c : Patch n Y, c.dom
  let P := fun (q : Q) (k : G.model) => A.eval q.1 (k,q.2.val)
  let B := Q × (Coord n →L[ℝ] ℝ)
  let D : B → Module.Dual ℝ G.model :=
    fun b => (b.2.comp (fderiv ℝ (P b.1) 0)).toLinearMap
  have sep : ∀ v : G.model, (∀ b, D b v = 0) → v = 0 := by
    intro v hv
    apply A.injective
    rw [map_zero]
    apply patch_ext
    intro c x hx
    rw [← A.rho_tangent c x hx v]
    let q : Q := ⟨c,x,hx⟩
    obtain ⟨f,_,hf⟩ := exists_dual_vector'' ℝ (fderiv ℝ (P q) 0 v)
    refine (norm_eq_zero.mp (hf.symm.trans (hv (q,f)))).trans ?_
    unfold patchField
    exact (map_zero _).symm
  obtain ⟨m,t,hb⟩ := chooseTests (Module.finrank ℝ G.model) G.model le_rfl D sep
  let c := fun j => (t j).1.1
  let x := fun j => (t j).1.2.val
  have hx (j) : x j ∈ (c j).dom := (t j).1.2.property
  let F := measurements A c
  have hF : ContDiffAt ℂ ∞ F (0,x) := by
    apply contDiffAt_pi.mpr
    intro j
    have hi : ContDiffAt ℂ ∞ (fun p : G.model × (Fin m → Coord n) => (p.1,p.2 j)) (0,x) :=
      contDiffAt_fst.prodMk ((contDiffAt_apply ℂ (fun _ : Fin m => Coord n) j x).comp
        (f := Prod.snd) (0,x) contDiffAt_snd)
    exact (A.eval_reg (c j) (x j) (hx j)).comp (f := fun p => (p.1,p.2 j)) (0,x) hi
  have dt : HasFDerivAt (fun k => F (k,x)) (fderiv ℂ (fun k => F (k,x)) 0) 0 :=
    ((hF.comp (f := fun k => (k,x)) (0 : G.model)
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasFDerivAt
  refine ⟨m,c,x,hx,hF,?_⟩
  intro a b hab
  apply hb.1
  funext j
  let S : (Fin m → Coord n) →L[ℝ] Coord n := ContinuousLinearMap.proj j
  have h := S.hasFDerivAt.comp 0 (dt.restrictScalars ℝ)
  have hj : fderiv ℝ (P (t j).1) 0 = _ := h.fderiv
  change (t j).2 (fderiv ℝ (P (t j).1) 0 a) = (t j).2 (fderiv ℝ (P (t j).1) 0 b)
  rw [hj]
  exact congrArg (t j).2 (congrFun hab j)

theorem correctingChart (G : ComplexManifold.{0}) [Group G.carrier]
    [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier] :
    ∀ᶠ x in 𝓝 (0 : G.model), ContMDiffAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) ∞ (complexFrame G).pt x := by
  let c := chartAt G.model (1 : G.carrier)
  let b := c 1
  have ht : b ∈ c.target := c.map_source (mem_chart_source _ _)
  have cb : ContMDiffOn 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) ∞ c.symm c.target := contMDiffOn_chart_symm
  have tb : Tendsto (fun x : G.model => x+b) (𝓝 0) (𝓝 b) := by
    simpa only [zero_add] using (continuous_id.add continuous_const).tendsto (0 : G.model)
      (f := fun x => x+b)
  filter_upwards [tb (c.open_target.mem_nhds ht)] with x hx
  have h : ContMDiffAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) ∞ (fun y : G.model => y+b) x :=
    contMDiffAt_iff_contDiffAt.mpr (contDiffAt_id.add contDiffAt_const)
  change ContMDiffAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) ∞
    (c.symm ∘ (fun y : G.model => y+b)) x
  exact (cb.contMDiffAt (c.open_target.mem_nhds hx)).comp x h

private theorem countableSlice (G : ComplexManifold.{0}) [Group G.carrier]
    [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier] (S : Set G.carrier)
    (hdis : ∀ g ∈ S, ∀ᶠ k in 𝓝 (0 : G.model), (complexFrame G).pt k * g ∈ S → k = 0) :
    S.Countable := by
  let _ : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  apply (HereditarilyLindelofSpace.isLindelof S).countable_of_isDiscrete
  apply IsDiscrete.of_nhdsWithin
  intro j hj
  let F := complexFrame G
  have hm : Tendsto (fun q => q * j⁻¹) (𝓝 j) (𝓝 1) := by
    simpa using (continuous_id.mul continuous_const).tendsto j (f := fun q => q*j⁻¹)
  have h := (F.read_lim.comp hm).eventually (hdis _ hj)
  have he : ∀ᶠ q in 𝓝[S] j, q = j := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [h,hm.eventually F.pt_read] with q hq hp hqS
    have hp' : F.pt (F.read (q*j⁻¹)) = q*j⁻¹ := hp
    have hz : F.read (q*j⁻¹) = 0 := by
      apply hq
      change F.pt (F.read (q*j⁻¹)) * j ∈ S
      rwa [hp',inv_mul_cancel_right]
    rw [hz,F.pt_zero] at hp'
    exact mul_inv_eq_one.mp hp'.symm
  intro s hs
  exact he.mono fun q hq => hq.symm ▸ (show j ∈ s from hs)

def observed (A : PolarizedAction L C) {m : ℕ} (c : Fin m → Patch n Y)
    (x : Fin m → Coord n) (g : G.carrier) := fun j => reader (c j) ((A.act g).e ((c j).param (x j)))

omit [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] in
private theorem obsContinuous (A : PolarizedAction L C) {m : ℕ} (c : Fin m → Patch n Y)
    (x : Fin m → Coord n) (hx : ∀ j, x j ∈ (c j).dom)
    {R : Type*} [TopologicalSpace R] {j : R → G.carrier} {t : R} (hj : j t = 1)
    (h : ∀ᶠ u in 𝓝 t, ∀ y, ContinuousAt (fun v => (A.act (j v)).e y) u) :
    ∀ᶠ u in 𝓝 t, ContinuousAt (observed A c x ∘ j) u ∧
      ∀ i, (A.act (j u)).e ((c i).param (x i)) ∈ chartSet (c i) := by
  have hr : ∀ᶠ u in 𝓝 t, ∀ i, (A.act (j u)).e ((c i).param (x i)) ∈ chartSet (c i) := by
    apply eventually_all.mpr
    intro i
    have hm : (A.act (j t)).e ((c i).param (x i)) ∈ chartSet (c i) := by
      rw [hj,A.one]
      exact ⟨x i,hx i,rfl⟩
    exact (h.self_of_nhds _).tendsto.eventually ((c i).openImage.mem_nhds hm)
  filter_upwards [h,hr] with u hu hr'
  refine ⟨continuousAt_pi.mpr ?_,hr'⟩
  intro i
  exact (readSpec (c i) (hr' i)).2.2.continuousAt.comp (f := fun v =>
    (A.act (j v)).e ((c i).param (x i))) (hu _)

omit [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] in
private theorem fixedSampleSet (A : PolarizedAction L C)
    {m : ℕ} (c : Fin m → Patch n Y) (x : Fin m → Coord n)
    (p : (Fin m → Coord n) →L[ℂ] G.model) (r : (Fin m → Coord n) → G.model)
    (V : Set (Fin m → Coord n))
    (hu : ∀ z ∈ V, ∀ᶠ k in 𝓝 0, p (measurements A c (k,z)) = p x → k = r z) :
    {g : G.carrier | observed A c x g ∈ V ∧
      (∀ i, (A.act g).e ((c i).param (x i)) ∈ chartSet (c i)) ∧
      p (observed A c x g) = p x}.Countable := by
  apply countableSlice G
  rintro g ⟨hv,hg,he⟩
  have h (k : G.model) : observed A c x ((complexFrame G).pt k * g) =
      measurements A c (k,observed A c x g) := by
    funext i
    simp only [observed,measurements,PolarizedAction.eval,A.mul,
      (readSpec (c i) (hg i)).2.1]
  have rz : 0 = r (observed A c x g) := by
    apply (hu _ hv).self_of_nhds
    rwa [← h,(complexFrame G).pt_zero,one_mul]
  filter_upwards [hu _ hv] with k hk hkg
  rw [← rz] at hk
  apply hk
  rw [← h]
  exact hkg.2.2

/-- Pointwise continuous families over locally connected parameter spaces
are recovered near the identity by a holomorphic function of finitely
many point evaluations. The group need not be compact or connected. -/
theorem observationCoordinates [CompactSpace Y] [T2Space Y]
    (A : PolarizedAction L C) :
    ∃ (m : ℕ) (c : Fin m → Patch n Y) (x : Fin m → Coord n) (r : (Fin m → Coord n) → G.model),
      (∀ i, x i ∈ (c i).dom) ∧ r x = 0 ∧ ContDiffAt ℂ ∞ r x ∧
      ∀ {R : Type} [TopologicalSpace R] [LocallyConnectedSpace R] (j : R → G.carrier) (t : R),
      j t = 1 → (∀ᶠ u in 𝓝 t, ∀ y, ContinuousAt (fun v => (A.act (j v)).e y) u) →
      ∀ᶠ u in 𝓝 t, j u = ((complexFrame G).pt (r (observed A c x (j u))))⁻¹ := by
  obtain ⟨m,c,x,hx,hreg,hinj⟩ := samples A
  have h0 : measurements A c (0,x) = x := funext fun i => A.eval_zero (c i) _ (hx i)
  obtain ⟨p,r,hr,dr,hs⟩ := correctPoints (measurements A c) x hreg h0 hinj
  obtain ⟨V,hV,oV,hxV⟩ := mem_nhds_iff.mp hs
  refine ⟨m,c,x,r,hx,hr,dr,?_⟩
  intro R _ _ j t hj hh
  let z := observed A c x
  have z0 : z 1 = x := by
    funext i
    simp only [z,observed,A.one]
    exact (Classical.choose_spec (patchInverse (c i))).1 (x i) (hx i)
  let k := (complexFrame G).pt ∘ r ∘ z ∘ j
  let u := fun v => k v * j v
  have kt : k t = 1 := by simp only [k,Function.comp_apply,hj,z0,hr,(complexFrame G).pt_zero]
  have ut : u t = 1 := by simp only [u,kt,hj,one_mul]
  have hz := obsContinuous A c x hx hj hh
  have ht : Tendsto (z ∘ j) (𝓝 t) (𝓝 x) := by
    simpa only [Function.comp_apply,hj,z0] using
      (show ContinuousAt (z ∘ j) t from hz.self_of_nhds.1).tendsto
  have ht' : Tendsto (r ∘ z ∘ j) (𝓝 t) (𝓝 0) := by
    simpa only [hr] using dr.continuousAt.tendsto.comp ht
  have hm : ∀ᶠ a in 𝓝 t, ∀ y, ContinuousAt (fun v => (A.act (u v)).e y) a := by
    filter_upwards [ht.eventually hs,hz,hh,ht'.eventually (correctingChart G)] with a ha hz' hj' hp
    have hk : ContinuousAt k a := hp.continuousAt.comp (ha.1.comp hz'.1)
    intro y
    have he : (fun v => (A.act (u v)).e y) =
        (fun p : G.carrier × Y => (A.act p.1).e p.2) ∘ (fun v => (k v,(A.act (j v)).e y)) :=
      funext fun v => A.mul _ _ _
    rw [he]
    exact A.cont.continuousAt.comp (hk.prodMk (hj' y))
  let W := {g : G.carrier | z g ∈ V ∧
      (∀ i, (A.act g).e ((c i).param (x i)) ∈ chartSet (c i)) ∧
      p (z g) = p x}
  have hW : W.Countable := fixedSampleSet A c x p r V (fun w hw => (hV hw).2.2)
  have hu := obsContinuous A c x hx ut hm
  have tu : Tendsto (z ∘ u) (𝓝 t) (𝓝 x) := by
    simpa only [Function.comp_apply,ut,z0] using
      (show ContinuousAt (z ∘ u) t from hu.self_of_nhds.1).tendsto
  let F := fun (g : G.carrier) (y : Y) => (A.act g).e y
  have near : ∀ᶠ a in 𝓝 t, u a ∈ W ∧ ContinuousAt (F ∘ u) a := by
    filter_upwards [tu.eventually (oV.mem_nhds hxV),hu,hm,hz,ht.eventually hs] with
      a ha hu' hm' hj' hr'
    refine ⟨⟨ha,hu'.2,?_⟩,continuousAt_pi.mpr hm'⟩
    have he : z (u a) = measurements A c (r (z (j a)),z (j a)) := by
      funext i
      simp only [z,observed,u,k,Function.comp_apply,measurements,PolarizedAction.eval,A.mul,
        (readSpec (c i) (hj'.2 i)).2.1]
    rw [he]
    exact hr'.2.1
  obtain ⟨D,⟨oD,td,hD⟩,sub⟩ := (LocallyConnectedSpace.open_connected_basis t).mem_iff.mp near
  have im : (F ∘ u) '' D ⊆ F '' W := by
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨u a,(sub ha).1,rfl⟩
  have con : ContinuousOn (F ∘ u) D := fun a ha => (sub ha).2.continuousWithinAt
  have eq := (hW.image F).isTotallyDisconnected _ im (hD.isPreconnected.image _ con)
  filter_upwards [oD.mem_nhds td] with a ha
  have h : u a = 1 := A.faithful
    ((eq (mem_image_of_mem _ ha) (mem_image_of_mem _ td)).trans (congrArg F ut))
  exact (inv_eq_of_mul_eq_one_right h).symm

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
