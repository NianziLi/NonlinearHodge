import NonlinearBKNMorphism.Geometry.KahlerFibrations.PolarizedActionDifferential
import NonlinearBKNMorphism.Geometry.KahlerFibrations.MatsushimaActionSplit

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


open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]
  {ι : Type*} {L : LineAtlas n Y ι} {om : Forms n Y}
  {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]
  {K J : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [Group J] [TopologicalSpace J]
  [IsTopologicalGroup J] [ChartedSpace K J] [LieGroup 𝓘(ℝ,K) ∞ J]

local notation "Z" => Coord n

namespace PolarizedAction
variable (A : PolarizedAction L (complexFrame G))

theorem injective : Function.Injective A.rho := by
  let _ : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  exact actionDerivative_injective (complexFrame G) A.act A.one A.mul A.cont A.faithful
    (fun c d x hx hy => (A.regular c d x hx hy).restrict_scalars ℝ) (A.rho.restrictScalars ℝ)
    A.rho_tangent

omit [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] in
theorem lift (g : G.carrier) : ∃ B, HolLift L (A.act g) B :=
  (A.image _).mpr ⟨g,fun _ => rfl⟩

omit [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] in
private lemma bihol_ext {a b : Bihol n Y} (h : ∀ y, a.e y = b.e y) : a = b := by
  have he : a.e = b.e := Homeomorph.ext h
  cases a
  cases b
  congr

/-- Restricting the given action to the stabilizer computes precisely
the composite infinitesimal action, using actual Lie group charts. -/
def compactAction [FiniteDimensional ℝ K] (hom : J →* G.carrier)
    (hs : ContMDiff 𝓘(ℝ,K) 𝓘(ℝ,G.model) ∞ (fun k => hom k))
    (hi : Function.Injective hom)
    (he : ∀ g, pull (A.act g) om = om ↔ ∃ k, hom k = g) :
    CompactAction L om (realFrame K J) ((A.rho.restrictScalars ℝ).comp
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
  have faithful : Function.Injective (fun g => fun y => (a g).e y) :=
    fun _ _ e => hi (A.faithful e)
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
  refine ⟨a,one,mul,cont,faithful,
    actionDerivative_injective C a one mul cont faithful reg θ tangent,?_,reg,tangent⟩
  intro b
  constructor
  · rintro ⟨hb,hl⟩
    obtain ⟨g,hg⟩ := (A.image b).mp hl
    have eq : A.act g = b := by
      exact bihol_ext hg
    obtain ⟨j,rfl⟩ := (he g).mp (by rw [eq,hb])
    exact ⟨j,hg⟩
  · rintro ⟨j,hj⟩
    have eq : a j = b := by
      exact bihol_ext hj
    rw [← eq]
    exact ⟨(he _).mpr ⟨j,rfl⟩,A.lift _⟩

/-- A one-parameter subgroup realizes every prescribed velocity of
the infinitesimal action, including on the level of patch derivatives. -/
theorem orbit {v : G.model} {γ : ℝ → G.carrier} (hγ : (complexFrame G).Line v γ) :
    Orbit L (fun t => A.act (γ t)) (A.rho v) := by
  let C := complexFrame G
  let f := fun p : ℝ × Z => (C.read (γ p.1),p.2)
  let T : ℝ × Z →L[ℝ] G.model × Z :=
    ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v)).comp (ContinuousLinearMap.fst ℝ ℝ Z) |>.prod
        (ContinuousLinearMap.snd ℝ ℝ Z)
  have hd (c : Patch n Y) (x : Z) (hx : x ∈ c.dom) :
      HasFDerivAt (fun p : ℝ × Z => reader c ((A.act (γ p.1)).e (c.param p.2)))
        ((fderiv ℝ (A.eval c) (0,x)).comp T) (0,x) := by
    have hfst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ Z) ((0:ℝ),x) :=
      hasFDerivAt_fst
    have hsnd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ Z) ((0:ℝ),x) :=
      hasFDerivAt_snd
    have hg : HasFDerivAt (fun t => C.read (γ t))
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v)
        (Prod.fst ((0:ℝ),x)) := hγ.deriv.hasFDerivAt
    have hf : HasFDerivAt f T (0,x) :=
      (hg.comp ((0:ℝ),x) hfst).prodMk hsnd
    have hs := ((A.eval_reg c x hx).restrict_scalars ℝ).differentiableAt (by simp)
    have hz : f (0,x) = (0,x) := by unfold f; rw [hγ.zero,C.read_one]
    have hw : HasFDerivAt (A.eval c) (fderiv ℝ (A.eval c) (0,x)) (f (0,x)) := by
      rw [hz]
      exact hs.hasFDerivAt
    apply (hw.comp (0,x) hf).congr_of_eventuallyEq
    filter_upwards [(continuous_fst.tendsto ((0:ℝ),x)).eventually
      (hγ.tend.eventually C.pt_read)] with p hp
    change reader c ((A.act (γ p.1)).e (c.param p.2)) =
      reader c ((A.act (C.pt (C.read (γ p.1)))).e (c.param p.2))
    rw [hp]
  refine ⟨fun y => by rw [hγ.zero,A.one],fun _ _ => A.lift _,?_,
    fun c x hx => (hd c x hx).differentiableAt,?_⟩
  · intro y
    have hc : ContinuousAt γ 0 := by unfold ContinuousAt; rw [hγ.zero]; exact hγ.tend
    have h₁ : ContinuousAt (fun q : ℝ × Y => γ q.1) (0,y) :=
      hc.comp (f := Prod.fst) (x := (0,y)) continuousAt_fst
    exact A.cont.continuousAt.comp (f := fun q : ℝ × Y => (γ q.1,q.2)) (h₁.prodMk continuousAt_snd)
  · intro c x hx
    have ht : T (1,0) = (v,0) := by simp [T]
    have he := ((A.eval_reg c x hx).differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ
    rw [(hd c x hx).fderiv,ContinuousLinearMap.comp_apply,ht,he.fderiv]
    exact (A.vector_eval v c x hx).symm

end PolarizedAction
end ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
end

noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Algebra.LieGroups.RealCenter

namespace ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima.PolarizedAction

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]
  {ι : Type*} {L : LineAtlas n Y ι} {om : Forms n Y}
  {E H : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [Group H] [TopologicalSpace H] {C : Frame H E} (A : PolarizedAction L C)

local notation "Z" => Coord n

/-- In a fixed chart the pullback coefficient is smooth as a bilinear map
in both the group parameter and the point. -/
private theorem smooth_pull_at_one (ho : Kahler om) (c : Patch n Y)
    (x : Z) (hx : x ∈ c.dom) :
    ContDiffAt ℝ ∞ (fun p : E × Z => pull (A.act (C.pt p.1)) om c p.2) (0,x) := by
  let F := A.eval c
  let R := fun p => (fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ E Z)
  have hf : ContDiffAt ℝ ∞ F (0,x) := (A.eval_reg c x hx).restrict_scalars ℝ
  have hr : ContDiffAt ℝ ∞ R (0,x) :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const
  have hω : ContDiffAt ℝ ∞ (om c) (F (0,x)) := by
    rw [show F (0,x) = x from A.eval_zero c x hx]
    exact (ho.1 c).1.contDiffAt (c.openDom.mem_nhds hx)
  have hb : ContDiffAt ℝ ∞
      (fun p => (ContinuousLinearMap.compL ℝ Z Z ℝ).flip (R p)) (0,x) :=
    (ContinuousLinearMap.compL ℝ Z Z ℝ).flip.contDiff.contDiffAt.comp (0,x) hr
  have ht := hb.clm_comp ((hω.comp (0,x) hf).clm_comp hr)
  have hd : ∀ᶠ p in 𝓝 ((0 : E),x), DifferentiableAt ℝ F p :=
    ((hf.of_le (m := 1) (by simp)).eventually (by simp)).mono
      (fun _ h => h.differentiableAt_one)
  have hs : Tendsto Prod.snd (𝓝 ((0 : E),x)) (𝓝 x) := continuousAt_snd
  have hg : Tendsto (fun p : E × Z => C.pt p.1) (𝓝 (0,x)) (𝓝 1) :=
    C.pt_lim.comp continuousAt_fst
  have hp : Tendsto (fun p : E × Z => c.param p.2) (𝓝 (0,x)) (𝓝 (c.param x)) :=
    (c.hol x hx).continuousAt.tendsto.comp hs
  have ha : Tendsto (fun p : E × Z => (A.act (C.pt p.1)).e (c.param p.2))
      (𝓝 (0,x)) (𝓝 (c.param x)) := by
    have h := (A.cont.tendsto (1,c.param x)).comp (hg.prodMk_nhds hp)
    rw [A.one] at h
    exact h
  apply ht.congr_of_eventuallyEq
  filter_upwards [hd,hs.eventually (c.openDom.eventually_mem hx),
    ha.eventually (c.openImage.eventually_mem ⟨x,hx,rfl⟩)] with p h hdom him
  let d := move (A.act (C.pt p.1)) c
  have he := transition_data d c (z := p.2) hdom him
  have hj : HasFDerivAt (fun y : Z => (p.1,y)) (ContinuousLinearMap.inr ℝ E Z) p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  have eq : fderiv ℝ (changeParam d c) p.2 = R p :=
    (h.hasFDerivAt.comp (f := fun y => (p.1,y)) p.2 hj).fderiv
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  have hv := ho.2 d c p.2 (changeParam d c) hdom he.1 he.2.1 he.2.2 u v
  rw [eq] at hv
  exact hv

/-- The pullback by a one-parameter subgroup is jointly smooth in the
time and chart coordinates. The first real parameter is passive. -/
theorem smooth_path (ho : Kahler om) {v : E} {γ : ℝ → H}
    (hγ : C.Line v γ) (hg : ContDiffAt ℝ ∞ (fun s => C.read (γ s)) 0)
    (c : Patch n Y) :
    ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × Z => pull (A.act (γ q.1.2)) om c q.2)
      (univ ×ˢ c.dom) := by
  intro q hq
  let t := q.1.2
  let d := move (A.act (γ t)) c
  let s := fun p : (ℝ × ℝ) × Z => p.1.2 - t
  let f := fun p : (ℝ × ℝ) × Z => (C.read (γ (s p)),p.2)
  have hs : ContDiffAt ℝ ∞ s q := contDiffAt_fst.snd.sub contDiffAt_const
  have h0 : s q = 0 := sub_self _
  have h₁ : ContDiffAt ℝ ∞ (fun r => C.read (γ r)) (s q) := by rw [h0]; exact hg
  have hf : ContDiffAt ℝ ∞ f q := (h₁.comp q hs).prodMk contDiffAt_snd
  have h₂ : ContDiffAt ℝ ∞ (fun p : E × Z => pull (A.act (C.pt p.1)) om d p.2) (f q) := by
    simp only [f,h0,hγ.zero,C.read_one]
    exact A.smooth_pull_at_one ho d q.2 hq.2
  have hm : Tendsto s (𝓝 q) (𝓝 0) := h0 ▸ hs.continuousAt.tendsto
  apply ContDiffAt.contDiffWithinAt
  apply (h₂.comp q hf).congr_of_eventuallyEq
  filter_upwards [(hγ.tend.comp hm).eventually C.pt_read] with p hp
  have he : C.pt (C.read (γ (s p))) * γ t = γ p.1.2 := by
    rw [show C.pt (C.read (γ (s p))) = γ (s p) from hp,← hγ.add,sub_add_cancel]
  have hd : move (A.act (γ p.1.2)) c = move (A.act (C.pt (C.read (γ (s p))))) d := by
    refine Patch.ext rfl ?_
    funext x
    rw [← he]
    exact A.mul _ _ _
  exact congrArg (fun a => om a p.2) hd

end ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima.PolarizedAction
end
