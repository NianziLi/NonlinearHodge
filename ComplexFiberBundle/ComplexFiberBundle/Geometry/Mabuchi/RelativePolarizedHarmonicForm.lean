import ComplexFiberBundle.Analysis.HarmonicMaps.HeatCompactRealForm
import ComplexFiberBundle.Geometry.HiggsBundles.PrincipalConnectionForms
import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedHamiltonianFiber
import ComplexFiberBundle.Geometry.Mabuchi.PolarizedHarmonicFamily
import Batteries.Tactic.OpenPrivate

noncomputable section
open NonlinearHodge.PaperGeometry TopologicalSpace ChartedSpace Filter Set
open scoped Manifold ContDiff Topology
open ComplexFiberBundle.Algebra.LieGroups
open NzLean.Algebra.RealFormDifferentialExtension (differential coordMap unitCoord)
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.Definition515
open NzLean.RelativelyKahlerFibrations.Lemma426

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames


/-- The smooth structure of the compact subgroup has ambient local retractions.
The velocity decomposition is expressed using the actual manifold differential
of its inclusion, as required in a reduction of a principal bundle. -/
theorem compactFormSlice (G : ComplexManifold.{0}) [Group G.carrier]
    [ConnectedSpace G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]
    [IsTopologicalGroup G.carrier]
    (K : Subgroup G.carrier) (hG : IsComplexReductive G.model G.carrier)
    (hK : CompactRealFormVelocity G K) :
    ∃ (X : Submodule ℝ G.model) (a : ChartedSpace X K),
      letI := a
      ∃ b : LieGroup 𝓘(ℝ,X) ∞ K,
        letI := b
        ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,G.model) ∞ K.subtype ∧
          Function.Bijective (fun z : X × X => tangentD ℝ X G.model K.subtype 1 z.1 +
            Complex.I • tangentD ℝ X G.model K.subtype 1 z.2) ∧
          ∀ k : K, ∃ ρ : G.carrier → K,
            (∀ᶠ h in 𝓝 (k : G.carrier), ContMDiffAt 𝓘(ℝ,G.model) 𝓘(ℝ,X) ∞ ρ h) ∧
            ∀ᶠ l : K in 𝓝 k, ρ (l : G.carrier) = l := by
  have : FiniteDimensional ℝ G.model := FiniteDimensional.trans ℝ ℂ G.model
  have : LieGroup 𝓘(ℝ,G.model) ∞ G.carrier := cartanRealLieGroup hG
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK.1
  obtain ⟨W,X,⟨A⟩⟩ := CosetDescent.exists_cosetBox (E := G.model) K
  let a := A.subgroupCharts
  have b : LieGroup 𝓘(ℝ,X) ∞ K := A.subgroup_lieGroup
  have hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,G.model) ∞ K.subtype := A.smooth_subtype
  let c (k : K) := A.chart (A.w₀,A.v₀) * (k : G.carrier)⁻¹
  let L (k : K) (g : G.carrier) := (A.chart.symm (c k * g)).2
  have he (j k : K) : L j k.val = chartAt X j k := rfl
  have hL (k : K) : ∀ᶠ g in 𝓝 (k : G.carrier),
      ContMDiffAt 𝓘(ℝ,G.model) 𝓘(ℝ,X) ∞ (L k) g := by
    have hp : c k * (k : G.carrier) ∈ A.patch := by
      unfold c
      rw [mul_assoc, inv_mul_cancel, mul_one]
      exact A.in_patch A.hw₀ A.hv₀
    have hm : ContMDiff 𝓘(ℝ,G.model) 𝓘(ℝ,G.model) ∞ (fun g : G.carrier => c k * g) :=
      contMDiff_const.mul contMDiff_id
    have hs : ContMDiff 𝓘(ℝ,W × X) 𝓘(ℝ,X) ∞ (fun p : W × X => p.2) :=
      contMDiff_iff_contDiff.mpr contDiff_snd
    filter_upwards [(hm.continuous.tendsto _).eventually (A.open_patch.mem_nhds hp)] with g hg
    exact (hs _).comp g ((A.smooth_symm_patch hg).comp g (hm g))
  refine ⟨X,a,b,hi,?_,?_⟩
  · have d : tangentD ℝ X G.model K.subtype 1 = differential X G.model K.subtype := by
      rw [tangentD,mfderiv,ite_eq_left ((hi 1).mdifferentiableAt (by simp))]
      change fderivWithin ℝ (coordMap X G.model K.subtype)
        (range (id : X → X)) (unitCoord X K) = _
      rw [Set.range_id,fderivWithin_univ]
      rfl
    rw [d]
    exact CompactFormComparison.split_of_velocity G K hK hi (L 1) (hL 1).self_of_nhds (he 1)
  · intro k
    let e := chartAt X k
    have hk : k ∈ e.source := mem_chart_source _ _
    have ht : L k k.val ∈ e.target := e.map_source hk
    refine ⟨e.symm ∘ L k,?_,?_⟩
    · have hn := (hL k).self_of_nhds.continuousAt.tendsto
      filter_upwards [hL k, hn.eventually (e.open_target.mem_nhds ht)] with g hg hu
      exact ((contMDiffOn_chart_symm (I := 𝓘(ℝ,X)) (x := k)).contMDiffAt
        (e.open_target.mem_nhds hu)).comp g hg
    · filter_upwards [e.open_source.mem_nhds hk] with j hj
      exact e.left_inv hj

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end

/-!
A subgroup of the polarized isometry group has a normalized moment map.
We restrict the chart differential and the associated Hamiltonian
construction without requiring the subgroup to contain every automorphism
preserving the form. This also permits a different ambient action on the
fiber, provided it agrees on the given subgroup.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.RelativeSymplectic (Form)
open NzLean.RelativelyKahlerFibrations.Lemma426
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative hiding pullAlong
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Geometry.KahlerFibrations.Coupling


open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedDescent
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives (kahlerVolume)
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Algebra.LieGroups.RealCenter

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames


open private in_chart param_derivative conjugation_derivative from
  ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedInfinitesimalAction



section Action

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y]
  {ι : Type*} {L : LineAtlas n Y ι} {om : Forms n Y}
  {K J : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [Group J] [TopologicalSpace J]

/-- The action properties needed for the forward implication. Only
preservation, with no equality of images, is used in every orbit. -/
private structure PreservingAction (L : LineAtlas n Y ι) (om : Forms n Y) (C : Frame J K)
    (rhoK : K →ₗ[ℝ] holFields (Coord n) Y) where
  act : J → Bihol n Y
  one : ∀ y, (act 1).e y = y
  mul : ∀ j k y, (act (j*k)).e y = (act j).e ((act k).e y)
  cont : Continuous (fun p : J × Y => (act p.1).e p.2)
  stabilizes : ∀ j, Stabilizes L om (act j)
  regular : ∀ c d : Patch n Y, ∀ x ∈ c.dom, c.param x ∈ chartSet d →
    ContDiffAt ℝ ∞ (fun p : K × (Coord n) => reader d ((act (C.pt p.1)).e (c.param p.2))) (0,x)
  tangent : ∀ c : Patch n Y, ∀ x ∈ c.dom, ∀ v,
    fderiv ℝ (fun z => reader c ((act (C.pt z)).e (c.param x))) 0 v = patchField (rhoK v) c x


variable {C : Frame J K} {rhoK : K →ₗ[ℝ] holFields (Coord n) Y} (A : PreservingAction L om C rhoK)

namespace PreservingAction

private def observe (c : Patch n Y) (x : (Coord n)) (z : K) := reader c ((A.act (C.pt z)).e (c.param x))

private lemma smooth_observe (c : Patch n Y) (x : (Coord n)) (hx : x ∈ c.dom) :
    ContDiffAt ℝ ∞ (A.observe c x) 0 :=
  (A.regular c c x hx ⟨x,hx,rfl⟩).comp (f := fun z => (z,x)) (0:K)
    (contDiffAt_id.prodMk contDiffAt_const)


variable [IsTopologicalGroup J] [FiniteDimensional ℝ K]
    [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]

include A in
/-- Integrating a tangent vector of the subgroup and acting on Y
produces the actual polarised flow of the infinitesimal field. -/
private theorem generated (v : K) : Infinitesimal L om (rhoK v) := by
  obtain ⟨γ,hγ,hg⟩ := C.lineExists v
  have hc : Continuous γ := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have ht : Tendsto (fun s => s-t) (𝓝 t) (𝓝 0) := by
      simpa using (continuous_id.sub continuous_const).tendsto t (f := fun s : ℝ => s-t)
    have ht' : Tendsto (fun s => γ (s-t) * γ t) (𝓝 t) (𝓝 (γ t)) := by
      simpa using (hγ.tend.comp ht).mul_const (γ t)
    exact ht'.congr' (Eventually.of_forall fun s => by rw [← hγ.add,sub_add_cancel])
  have shift (t : ℝ) : ∀ᶠ s in 𝓝 t, γ s = C.pt (C.read (γ (s-t))) * γ t := by
    have ht : Tendsto (fun s => s-t) (𝓝 t) (𝓝 0) := by
      simpa using (continuous_id.sub continuous_const).tendsto t (f := fun s : ℝ => s-t)
    filter_upwards [(hγ.tend.comp ht).eventually C.pt_read] with s hs
    rw [show C.pt (C.read (γ (s-t))) = γ (s-t) from hs,← hγ.add,sub_add_cancel]
  obtain ⟨F,hF⟩ := compactHolomorphicFlow (rhoK v)
  have hz (y) : (A.act (γ 0)).e y = y := by rw [hγ.zero,A.one]
  have ha (t s y) : (A.act (γ (t+s))).e y = (A.act (γ t)).e ((A.act (γ s)).e y) := by
    rw [hγ.add,A.mul]
  have hj : Continuous (fun p : ℝ × Y => (A.act (γ p.1)).e p.2) :=
    A.cont.comp ((hc.comp continuous_fst).prodMk continuous_snd)
  have hm (c d : Patch n Y) (t : ℝ) (x : (Coord n)) (hx : x ∈ c.dom)
      (hy : (A.act (γ t)).e (c.param x) ∈ chartSet d) :
      ContDiffAt ℝ ∞ (fun p : ℝ × (Coord n) => reader d ((A.act (γ p.1)).e (c.param p.2))) (t,x) := by
    let c' := move (A.act (γ t)) c
    let f := fun p : ℝ × (Coord n) => (C.read (γ (p.1-t)),p.2)
    have h₁ : ContDiffAt ℝ ∞ (fun s => C.read (γ s)) (((t,x) : ℝ × (Coord n)).1-t) := by
      simp only [sub_self]
      exact hg
    have h₂ : ContDiffAt ℝ ∞ f (t,x) :=
      (h₁.comp (f := fun p : ℝ × Coord n => p.1-t) (t,x) (contDiffAt_fst.sub contDiffAt_const)).prodMk contDiffAt_snd
    have h₃ : ContDiffAt ℝ ∞ (fun p : K × (Coord n) =>
        reader d ((A.act (C.pt p.1)).e (c'.param p.2))) (f (t,x)) := by
      simp only [f,sub_self,hγ.zero,C.read_one]
      exact A.regular c' d x hx hy
    apply (h₃.comp (t,x) h₂).congr_of_eventuallyEq
    filter_upwards [(continuous_fst.tendsto (t,x)).eventually (shift t)] with p hp
    change reader d ((A.act (γ p.1)).e (c.param p.2)) =
      reader d ((A.act (C.pt (C.read (γ (p.1-t))))).e ((A.act (γ t)).e (c.param p.2)))
    rw [hp,A.mul]
  have hv (d : Patch n Y) (t : ℝ) (y : Y) (hy : (A.act (γ t)).e y ∈ chartSet d) :
      HasDerivAt (fun s => reader d ((A.act (γ s)).e y))
        (patchField (rhoK v) d (reader d ((A.act (γ t)).e y))) t := by
    let x := reader d ((A.act (γ t)).e y)
    have hx : x ∈ d.dom := (readSpec d hy).1
    have hh : HasFDerivAt (A.observe d x) (fderiv ℝ (A.observe d x) 0) (C.read (γ 0)) := by
      rw [hγ.zero,C.read_one]
      exact ((A.smooth_observe d x hx).differentiableAt (by simp)).hasFDerivAt
    have hd : HasDerivAt (fun s => A.observe d x (C.read (γ s))) (patchField (rhoK v) d x)
        (t-t) := by
      rw [sub_self,← A.tangent d x hx]
      exact hh.comp_hasDerivAt 0 hγ.deriv
    apply (hd.comp_sub_const t t).congr_of_eventuallyEq
    filter_upwards [shift t] with s hs
    rw [hs,A.mul]
    unfold observe
    rw [show d.param x = (A.act (γ t)).e y from (readSpec d hy).2.1]
  have hol : ∀ c, ContDiffOn ℂ ∞ (patchField (rhoK v) c) c.dom := hF ▸ F.hol
  exact ⟨⟨fun t => A.act (γ t),patchField (rhoK v),hol,hz,ha,hj,hm,hv⟩,
    fun _ _ _ => rfl,fun t => A.stabilizes (γ t)⟩


end PreservingAction
end Action

section Restrict
variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]
  {ι : Type*} {L : LineAtlas n Y ι} {om : Forms n Y}
  {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]
  {K J : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [Group J] [TopologicalSpace J]
  [IsTopologicalGroup J] [ChartedSpace K J] [LieGroup 𝓘(ℝ,K) ∞ J]


local notation "Z" => Coord n
/-- The chain rule identifies the infinitesimal action after restriction. -/
private def preservingRestriction (A : PolarizedAction L (complexFrame G))
    (hom : J →* G.carrier)
    (hs : ContMDiff 𝓘(ℝ,K) 𝓘(ℝ,G.model) ∞ (fun k => hom k))
    (he : ∀ k, pull (A.act (hom k)) om = om) :
    PreservingAction L om (realFrame K J) ((A.rho.restrictScalars ℝ).comp
      (tangentD ℝ K G.model (fun j => hom j) 1).toLinearMap) := by
  let D := complexFrame G
  let C := realFrame K J
  let f := fun z => D.read (hom (C.pt z))
  let d := tangentD ℝ K G.model (fun j => hom j) 1
  let θ := (A.rho.restrictScalars ℝ).comp d.toLinearMap
  let a := fun k => A.act (hom k)
  have one : ∀ y, (a 1).e y = y := by intro y; unfold a; rw [map_one,A.one]
  have mul : ∀ g h y, (a (g*h)).e y = (a g).e ((a h).e y) := by
    intro g h y
    unfold a
    rw [map_mul,A.mul]
  have cont : Continuous (fun p : J × Y => (a p.1).e p.2) :=
    A.cont.comp ((hs.continuous.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨hf,hd⟩ := homInChart hom hs
  change ContDiffAt ℝ ∞ f 0 at hf
  change fderiv ℝ f 0 = d at hd
  have f0 : f 0 = 0 := by unfold f; rw [C.pt_zero,map_one,D.read_one]
  have ht : Tendsto (fun z => hom (C.pt z)) (𝓝 0) (𝓝 1) := by
    simpa only [Function.comp_def,map_one] using (hs.continuous.tendsto 1).comp C.pt_lim
  have hu : ∀ᶠ z in 𝓝 0, hom (C.pt z) = D.pt (f z) :=
    (ht.eventually D.pt_read).mono fun _ hz => hz.symm
  have reg (c e : Patch n Y) (x : Z) (hx : x ∈ c.dom) (hy : c.param x ∈ chartSet e) :
      ContDiffAt ℝ ∞ (fun p : K × (Coord n) => reader e ((a (C.pt p.1)).e (c.param p.2))) (0,x) := by
    have hm : ContDiffAt ℝ ∞ (fun p : K × Z => (f p.1,p.2)) (0,x) :=
      (hf.comp (0,x) contDiffAt_fst).prodMk contDiffAt_snd
    have hw := (A.regular c e x hx hy).restrict_scalars ℝ
    rw [← f0] at hw
    apply (hw.comp (0,x) hm).congr_of_eventuallyEq
    filter_upwards [(continuous_fst.tendsto (0,x)).eventually hu] with p hp
    unfold a
    rw [hp]
    rfl
  have tangent (c : Patch n Y) (x : Z) (hx : x ∈ c.dom) (v : K) :
      fderiv ℝ (fun z => reader c ((a (C.pt z)).e (c.param x))) 0 v =
        patchField (θ v) c x := by
    have heq : (fun z => reader c ((a (C.pt z)).e (c.param x))) =ᶠ[𝓝 0]
        (fun z => A.eval c (z,x)) ∘ f := by
      filter_upwards [hu] with z hz
      unfold a
      rw [hz]
      rfl
    have hg : DifferentiableAt ℝ (fun z => A.eval c (z,x)) (f 0) := by
      rw [f0]
      exact (((A.eval_reg c x hx).restrict_scalars ℝ).differentiableAt (by simp)).comp
        (f := fun z => (z,x)) (0:G.model) (differentiableAt_id.prodMk (differentiableAt_const x))
    rw [heq.fderiv_eq,fderiv_comp _ hg (hf.differentiableAt (by simp)),hd,f0]
    exact A.rho_tangent c x hx (d v)
  exact ⟨a,one,mul,cont,fun k => ⟨he k,A.lift _⟩,reg,tangent⟩

end Restrict

section Tangent
variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] {ι : Type*} {L : LineAtlas n Y ι} {om : Forms n Y}
  {K J : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [Group J] [TopologicalSpace J]
  [IsTopologicalGroup J] [ChartedSpace K J] [LieGroup 𝓘(ℝ,K) ∞ J]
  {rhoK : K →ₗ[ℝ] holFields (Coord n) Y}

local notation "Z" => Coord n
variable (A : PreservingAction L om (realFrame K J) rhoK)

private lemma observe_reg (c : Patch n Y) (x : Z) (hx : x ∈ c.dom) :
    DifferentiableAt ℝ (fun z => reader c ((A.act ((realFrame K J).pt z)).e (c.param x))) 0 :=
  ((A.regular c c x hx ⟨x,hx,rfl⟩).comp (f := fun z => (z,x)) (0:K)
    (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)

private lemma near_chart (c : Patch n Y) (x : Z) (hx : x ∈ c.dom) :
    ∀ᶠ z in 𝓝 0, (A.act ((realFrame K J).pt z)).e (c.param x) ∈ chartSet c := by
  have hf : Continuous (fun q => (A.act q).e (c.param x)) :=
    A.cont.comp (continuous_id.prodMk continuous_const)
  have ht := (hf.tendsto 1).comp (realFrame K J).pt_lim
  rw [A.one] at ht
  exact ht.eventually (c.openImage.mem_nhds ⟨x,hx,rfl⟩)

private lemma orbit_tangent (a : K) (c : Patch n Y) (x : Z) (hx : x ∈ c.dom) :
    tangentD ℝ Z Z c.param x (patchField (rhoK a) c x) =
      tangentD ℝ K Z (fun k => (A.act k).e (c.param x)) 1 a := by
  let g := fun k => (A.act k).e (c.param x)
  let u := fun z => reader c (g ((realFrame K J).pt z))
  let j := chartAt K (1:J)
  let b := j 1
  have h0 : g 1 = c.param x := A.one _
  have hu : u 0 = x := by rw [show u 0 = reader c (g ((realFrame K J).pt 0)) from rfl,(realFrame K J).pt_zero,h0,read_param_c c hx]
  have hcont : Continuous g := A.cont.comp (continuous_id.prodMk continuous_const)
  have hd : HasFDerivAt (fun z => chartAt Z (g 1) (g ((realFrame K J).pt z)))
      ((tangentD ℝ Z Z c.param x).comp (fderiv ℝ u 0)) 0 := by
    have hp := param_derivative c x hx
    have hp' : HasFDerivAt (fun z => chartAt Z (c.param x) (c.param z))
        (tangentD ℝ Z Z c.param x) (u 0) := by rw [hu]; exact hp
    rw [h0]
    apply (hp'.comp 0 (observe_reg A c x hx).hasFDerivAt).congr_of_eventuallyEq
    filter_upwards [near_chart A c x hx] with z hz
    exact congrArg (chartAt Z (c.param x)) (readSpec c hz).2.1.symm
  have ht : HasFDerivAt (fun z => z-b) (ContinuousLinearMap.id ℝ K) b :=
    (hasFDerivAt_id (𝕜 := ℝ) b).sub_const b
  have hd' : HasFDerivAt (fun z => chartAt Z (g 1) (g ((realFrame K J).pt z)))
      ((tangentD ℝ Z Z c.param x).comp (fderiv ℝ u 0)) (b-b) := by
    rwa [sub_self]
  have he : tangentD ℝ K Z g 1 = (tangentD ℝ Z Z c.param x).comp (fderiv ℝ u 0) := by
    apply in_chart hcont.continuousAt
    have hh := hd'.comp (f := fun z => z-b) b ht
    refine hh.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    change chartAt Z (g 1) (g (j.symm z)) = chartAt Z (g 1) (g (j.symm (z-b+b)))
    rw [sub_add_cancel]
  rw [← A.tangent c x hx]
  exact (DFunLike.congr_fun he a).symm

private lemma moved_reader (k p : J) (c : Patch n Y) (x : Z)
    (h : (A.act p).e ((A.act k).e (c.param x)) ∈ chartSet (move (A.act k) c)) :
    reader (move (A.act k) c) ((A.act p).e ((A.act k).e (c.param x))) =
      reader c ((A.act (k⁻¹ * p * k)).e (c.param x)) := by
  let y := (A.act p).e ((A.act k).e (c.param x))
  let w := reader (move (A.act k) c) y
  have hw : (A.act k).e (c.param w) = y := (readSpec (move (A.act k) c) h).2.1
  have hz : (A.act (k⁻¹ * p * k)).e (c.param x) = c.param w := by
    rw [A.mul,A.mul]
    change (A.act k⁻¹).e y = c.param w
    rw [← hw,← A.mul,inv_mul_cancel,A.one]
  rw [hz]
  exact (read_param_c c (readSpec (move (A.act k) c) h).1).symm

private lemma patch_ad (k : J) (a : K) (c : Patch n Y) (x : Z) (hx : x ∈ c.dom) :
    patchField (rhoK a) (move (A.act k) c) x =
      patchField (rhoK (tangentD ℝ K K (fun t : J => k⁻¹ * t * k) 1 a)) c x := by
  let U := fun z => reader c ((A.act ((realFrame K J).pt z)).e (c.param x))
  let g := fun z => k⁻¹ * (realFrame K J).pt z * k
  let d := move (A.act k) c
  let T := fun z => (realFrame K J).read (g z)
  have h0 : T 0 = 0 := by
    unfold T g
    rw [(realFrame K J).pt_zero,mul_one,inv_mul_cancel,(realFrame K J).read_one]
  have ht : Tendsto g (𝓝 0) (𝓝 1) := by
    simpa only [mul_one,inv_mul_cancel] using ((realFrame K J).pt_lim.const_mul k⁻¹).mul_const k
  have he : (fun z => reader d ((A.act ((realFrame K J).pt z)).e (d.param x))) =ᶠ[𝓝 0] U ∘ T := by
    filter_upwards [near_chart A d x hx,ht.eventually (realFrame K J).pt_read] with z hz hg
    change reader d ((A.act ((realFrame K J).pt z)).e (d.param x)) =
      reader c ((A.act ((realFrame K J).pt ((realFrame K J).read (g z)))).e (c.param x))
    rw [show (realFrame K J).pt ((realFrame K J).read (g z)) = g z from hg]
    exact moved_reader A k ((realFrame K J).pt z) c x hz
  have hu : HasFDerivAt U (fderiv ℝ U 0) (T 0) := by
    rw [h0]
    exact (observe_reg A c x hx).hasFDerivAt
  have hh := hu.comp (f := T) 0 (conjugation_derivative (K := K) k)
  rw [← A.tangent d x hx,he.fderiv_eq]
  change fderiv ℝ (U ∘ T) 0 a = _
  rw [show fderiv ℝ (U ∘ T) 0 = _ from hh.fderiv,ContinuousLinearMap.comp_apply]
  exact A.tangent c x hx _

variable [FiniteDimensional ℝ K] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
  [T2Space Y] [CompactSpace Y]

/-- The infinitesimal action lands in Hamiltonian fields. Its tangent
vectors are those of the actual orbits and its pullback transforms by
the differential of inverse conjugation. -/
private theorem preservingInfinitesimalAction (ho : Kahler om) (hL : InChernClass L om) :
    ∃ R : K →ₗ[ℝ] hamiltonians om,
      (∀ a (c : Patch n Y) x, x ∈ c.dom →
        tangentD ℝ Z Z c.param x (patchField (R a).val c x) =
          tangentD ℝ K Z (fun k => (A.act k).e (c.param x)) 1 a) ∧
      (∀ k a, inverseAdjoint (A.act k) (A.stabilizes k).1 (R a) =
        R (tangentD ℝ K K (fun t : J => k⁻¹ * t * k) 1 a)) ∧
      ∀ a, (R a).val = rhoK a := by
  have hm (a : K) : rhoK a ∈ hamiltonians om :=
    (mem_hamiltonians _).mpr ((infinitesimal_iff ho hL _).mp (A.generated a))
  let R := rhoK.codRestrict (hamiltonians om) hm
  refine ⟨R,orbit_tangent A,?_,fun _ => rfl⟩
  intro k a
  apply Subtype.ext
  change pullField (A.act k) (rhoK a) = rhoK _
  apply patch_ext
  intro c x hx
  rw [pullField_patch _ _ c x hx]
  exact patch_ad A k a c x hx


end Tangent

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]
  [IsManifold 𝓘(ℝ,Coord n) ∞ Y]
  {ι : Type*} {L : LineAtlas n Y ι} {om : Forms n Y}

variable [CompactSpace Y] [T2Space Y]
  {K J U : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [Group J] [TopologicalSpace J] [ChartedSpace K J] [LieGroup 𝓘(ℝ,K) ∞ J]
  {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]

local notation "E" => Coord n
/-- A moment map for an arbitrary ambient action whose restriction agrees
with a smooth homomorphism to the polarized stabilizer. -/
theorem subgroupHamiltonianData [Group U] [MulAction U Y]
    (j : J →* U) (κ : J →* G.carrier)
    (hκ : ContMDiff 𝓘(ℝ,K) 𝓘(ℝ,G.model) ∞ (fun k => κ k))
    (A : PolarizedAction L (complexFrame G))
    (hact : ∀ k y, (A.act (κ k)).e y = j k • y)
    (hstab : ∀ k, pull (A.act (κ k)) om = om)
    (ho : Kahler om) (hL : InChernClass L om) :
    ∃ M : HamiltonianData (K := K) j E Y, Represents M.form om ∧
      (∀ y : Y, ∀ a : K, (∫ z in connectedComponent y, M.moment z a ∂kahlerVolume om) = 0) ∧
      ∀ f : Y → ℝ, ScalarInCharts n M.form f ↔
        ∀ c : Patch n Y, ∀ x ∈ c.dom, CscK.scalar (om c) x = f (c.param x) := by
  let : IsTopologicalGroup J := topologicalGroup_of_lieGroup 𝓘(ℝ,K) ∞
  let B := preservingRestriction A κ hκ hstab
  have hact : ∀ k y, (B.act k).e y = j k • y := hact
  obtain ⟨θ,hθ,hclosed,ht,hp⟩ := intrinsicTensor ho
  obtain ⟨_,_,_,μ,_,hn,he⟩ := polarizedKillingPotentials ho hL
  obtain ⟨Z,hZ,hconj,_⟩ := preservingInfinitesimalAction B ho hL
  let M : HamiltonianData (K := K) j E Y :=
    { form := θ
      smoothClosed := hclosed
      type11 := ht
      positive := hp
      invariant := by
        intro k y u v
        have hfun : (fun z => j k • z) = ⇑(B.act k).e := funext fun z => (hact k z).symm
        rw [hfun,← hact]
        exact invariant_in_charts hθ (B.act k) (B.stabilizes k).1 y u v
      moment := momentOn μ Z
      smoothMoment := smooth_moment Z hn
      equivariant := by
        intro k y a
        change μ (j k • y) (Z a) = μ y (Z _)
        rw [← hact,(he (B.act k) (B.stabilizes k)).2.2,hconj]
      hamiltonian := by
        intro y a w
        have hfun : (fun k => j k • y) = (fun k => (B.act k).e y) :=
          funext fun k => (hact k y).symm
        rw [hfun]
        exact hamiltonian_of_chart_moment hθ Z hn B.act hZ y a w }
  exact ⟨M,hθ,fun y a => (hn (Z a)).2.2 y,scalarInCharts_iff_patches hθ⟩

/-- A smooth embedded subgroup preserving the chosen polarized form has
a moment map normalized on each component. -/
theorem subgroupHamiltonianFiber [MulAction G.carrier Y]
    (κ : J →* G.carrier) (hκ : ContMDiff 𝓘(ℝ,K) 𝓘(ℝ,G.model) ∞ (fun j => κ j))
    (_hi : Function.Injective κ)
    (A : PolarizedAction L (complexFrame G))
    (hact : ∀ g y, (A.act g).e y = g • y)
    (hstab : ∀ k, pull (A.act (κ k)) om = om)
    (ho : Kahler om) (hL : InChernClass L om) :
    ∃ M : HamiltonianData (K := K) κ E Y, Represents M.form om ∧
      (∀ y : Y, ∀ a : K, (∫ z in connectedComponent y, M.moment z a ∂kahlerVolume om) = 0) ∧
      ∀ f : Y → ℝ, ScalarInCharts n M.form f ↔
        ∀ c : Patch n Y, ∀ x ∈ c.dom, CscK.scalar (om c) x = f (c.param x) := by
  exact subgroupHamiltonianData κ κ hκ A (fun k => hact (κ k)) hstab ho hL

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end

noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Suspension
open NonlinearHodge.PaperGeometry.RelativeSymplectic (Form)
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass (HolomorphicAction IsKahler)
open NzLean.NonlinearHarmonicMetrics.Lemma511 (FlatTotal xRep pRep)
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive (pullTwo)
open NzLean.NonlinearHarmonicMetrics.FlatFrameSmoothnessCriterion
  (fiberCoordinates SmoothVertical flatForm principalForm)
open NzLean.NonlinearHarmonicMetrics.Corollary513 (metricStabilizer MetricInFrames)
open NzLean.NonlinearHarmonicMetrics.Definition515
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open ComplexFiberBundle.Algebra.LieGroups
open ComplexFiberBundle.Analysis.HarmonicMaps
open ComplexFiberBundle.Algebra.LieGroups.FixedClassLift
open CompactRealFormMetricDescent CartanGeometry HeatFlow HeatFlow.Parabolic
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Geometry.KahlerFibrations.Coupling
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedDescent

open NzLean.RelativelyKahlerFibrations.Lemma426
open NzLean.RelativelyKahlerFibrations.Corollary427
open ComplexFiberBundle.Geometry.KahlerFibrations.Reduction
open ComplexFiberBundle.Geometry.ChernConnections.Assoc423 (realManifold)
open NzLean.NonlinearHarmonicMetrics.Lemma511 (PrincipalTotal evaluateP)
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames


variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ⊤ Y]
  [T2Space Y] [SecondCountableTopology Y]
  {om : Forms n Y}
  {G : ComplexManifold.{0}} [Group G.carrier] [IsTopologicalGroup G.carrier]
  [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]

local notation "V" => Coord n
local notation "F" => fiberManifold n Y

section ReducedForms
variable [CompactSpace Y] {ι : Type*} {L : LineAtlas n Y ι}
  {S P H X : ComplexManifold.{0}} [Group H.carrier]
  [LieGroup 𝓘(ℂ,H.model) ∞ H.carrier] [MulAction H.carrier Y]
  {K J D R : Type}
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [Group J] [TopologicalSpace J] [SecondCountableTopology J]
  [ChartedSpace K J] [LieGroup 𝓘(ℝ,K) ∞ J]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace R] [ChartedSpace D R] [IsManifold 𝓘(ℝ,D) ∞ R]
  {φ : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier}

omit [IsTopologicalGroup G.carrier] in
/-- A reduction whose action factors through polarized isometries yields a
relatively Kähler form. Its evaluation in every reduced frame represents
the original polarized form. -/
theorem reducedCouplingForm
    (A : PolarizedAction L (complexFrame G)) (ho : Kahler om)
    (hL : InChernClass L om) (r : ℝ)
    (hc : ∀ c : Patch n Y, ∀ x ∈ c.dom, CscK.scalar (om c) x = r)
    (Q : AssociatedQuotient φ V X.model Y X.carrier)
    (i : WeakReduction φ J K D R) (hs : i.split)
    (κ : J →* G.carrier)
    (hκ : ContMDiff 𝓘(ℝ,K) 𝓘(ℝ,G.model) ∞ (fun k => κ k))
    (he : ∀ k y, (A.act (κ k)).e y = i.hom k • y)
    (hk : ∀ k, pull (A.act (κ k)) om = om) :
    ∃ η : RelativeKahlerOn Q,
      (∀ p : R, Represents (pullAlong V (fun y : Y => Q.q (i.inc p,y)) η.form) om) ∧
      (∀ (s : S.carrier) (p : P.carrier) (hp : φ.proj p = s),
        letI : ChartedSpace V {x : X.carrier // Q.f x = s} :=
          (frameHomeomorph (Y := F) Q p s hp).chartedSpace
        ScalarInCharts n (pullAlong V
          (Subtype.val : {x : X.carrier // Q.f x = s} → X.carrier) η.form) (fun _ => r)) ∧
      ∃ B : ∀ x : X.carrier, TangentSequence.HorizontalLift
          (E := X.model) (B := S.model) Q.f x,
        OrthogonalLift S X Q.f η.form B ∧ RelativelyHolomorphic S X Q.f B := by
  have : IsManifold 𝓘(ℝ,V) ∞ Y := realManifold F
  obtain ⟨_,_,AK,hB,_,hker,_⟩ := i.horizontalConnection hs
  have h : HorizontalInIntersection i AK := by
    intro p v hv
    have h0 := hB p v
    rw [hv,map_zero] at h0
    exact ((hker p (i.di p v)).mp h0).2
  obtain ⟨M,hM,_,hsc⟩ := subgroupHamiltonianData i.hom κ hκ A he hk ho hL
  obtain ⟨η,hη,_,hf,hB⟩ := couplingFiberIsometries (Y := F) Q i hs AK h M n
    (fun _ => r) ((hsc _).mpr hc)
  refine ⟨η,?_,hf.cscK,hB⟩
  intro p
  have hq : pullAlong V (fun y : Y => Q.q (i.inc p,y)) η.form = M.form := hη.frame p
  exact hq.symm ▸ hM

end ReducedForms

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
