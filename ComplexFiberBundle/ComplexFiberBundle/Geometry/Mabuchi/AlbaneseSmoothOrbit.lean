import ComplexFiberBundle.Geometry.Mabuchi.AlbaneseTransport
import ComplexFiberBundle.Geometry.Mabuchi.AlbaneseGeodesicOrbit
import ComplexFiberBundle.Geometry.Mabuchi.SmoothPotentialFamilies

noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Algebra.LieGroups.RealCenter


open ComplexFiberBundle.Geometry.KahlerFibrations.CscK
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.Orbit.LieChart
open NonlinearHodge.PaperGeometry

namespace ComplexFiberBundle.Geometry.Mabuchi.Albanese
open InducedOrbit Orbit
section Local
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]
  {Ω : Forms n Y}
  {E H : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [Group H] [TopologicalSpace H] {C : Frame H E} (A : Action n Y C)

local notation "Z" => Coord n

/-- In a fixed chart the pullback coefficient is smooth as a bilinear map
in both the group parameter and the point. -/
private theorem smooth_pull_at_one (ho : Kahler Ω) (c : Patch n Y)
    (x : Z) (hx : x ∈ c.dom) :
    ContDiffAt ℝ ∞ (fun p : E × Z => pull (A.act (C.pt p.1)) Ω c p.2) (0,x) := by
  let F := A.eval c
  let R := fun p => (fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ E Z)
  have hf : ContDiffAt ℝ ∞ F (0,x) := (A.eval_reg c x hx).restrict_scalars ℝ
  have hr : ContDiffAt ℝ ∞ R (0,x) :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const
  have hω : ContDiffAt ℝ ∞ (Ω c) (F (0,x)) := by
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


end Local

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y] [MeasurableSpace Y]
  {R T : Type} [NormedAddCommGroup R] [NormedSpace ℂ R] [TopologicalSpace T]
  {a : AlbaneseMap n Y R T}
  {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]
  {Ω : Forms n Y}

local notation "Z" => Coord n
local notation "I₀" => Icc (0:ℝ) 1

/-- Membership in a common connected family of smooth cscK metrics.
The class condition is pointwise existence of a global potential.
No smooth choice of potentials or automorphisms is part of this definition. -/
def SmoothlyLinked (Ω v : Forms n Y) : Prop :=
  ∃ (E S : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (_ : TopologicalSpace S) (_ : ChartedSpace E S)
    (_ : IsManifold 𝓘(ℝ,E) ∞ S) (b d : S) (η : S → Forms n Y),
    (∀ s, PotentialClass Ω (η s)) ∧
    (∀ s, ∃ r : ℝ, ∀ c : Patch n Y, ∀ x ∈ c.dom, scalar (η s c) x = r) ∧
    (∀ s (c : Patch n Y), ContDiffOn ℝ ∞
      (fun p : E × Z => η ((chartAt E s).symm p.1) c p.2) ((chartAt E s).target ×ˢ c.dom)) ∧
    d ∈ connectedComponent b ∧ η b = Ω ∧ η d = v

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]
  [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]

private theorem radial_match (A : KernelGroup a G) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {U : Set E}
    (hU : IsOpen U) (η : E → Forms n Y)
    (hs : ∀ c : Patch n Y, ContDiffOn ℝ ∞ (fun p : E × Z => η p.1 c p.2) (U ×ˢ c.dom))
    (ho : ∀ x ∈ U, PotentialClass Ω (η x))
    (hc : ∀ x ∈ U, ∃ r : ℝ, ∀ c : Patch n Y, ∀ z ∈ c.dom, scalar (η x c) z = r)
    (x₀ : E) (hx : x₀ ∈ U) :
    ∀ᶠ x in 𝓝 x₀, ∃ g, pull (A.act g) (η x) = η x₀ := by
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  obtain ⟨p,_,hp,he⟩ := LocalPoisson.smooth_potential_families y hU (ho x₀ hx).1 ho
    (fun c v w => ((hs c).clm_apply contDiffOn_const).clm_apply contDiffOn_const)
  obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp hU x₀ hx
  let V := Metric.ball x₀ r
  have hV : IsOpen V := Metric.isOpen_ball
  have hx' : x₀ ∈ V := Metric.mem_ball_self hr
  let ℓ := fun z : E × ℝ => AffineMap.lineMap x₀ z.1 z.2
  let D := ℓ ⁻¹' U
  have hℓ : ContDiff ℝ ∞ ℓ :=
    (contDiff_snd.smul (contDiff_fst.sub contDiff_const)).add contDiff_const
  have hD : IsOpen D := hU.preimage hℓ.continuous
  have ht : V ×ˢ I₀ ⊆ D := fun _ hz =>
    hr' ((convex_ball x₀ r).lineMap_mem hx' hz.1 hz.2)
  let ρ := fun (x : E) (t : ℝ) => η (ℓ (x,t))
  have hs' (c : Patch n Y) : ContDiffOn ℝ ∞
      (fun p : (E × ℝ) × Z => ρ p.1.1 p.1.2 c p.2) (D ×ˢ c.dom) :=
    (hs c).comp (f := fun z : (E × ℝ) × Z => (ℓ z.1,z.2))
      ((hℓ.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun _ h => ⟨h.1,h.2⟩)

  have hp' (c : Patch n Y) : ContDiffOn ℝ ∞
      (fun z : (E × ℝ) × Z => p (ℓ z.1) (c.param z.2)) (D ×ˢ c.dom) :=
    (hp c).comp (f := fun z : (E × ℝ) × Z => (ℓ z.1,z.2))
      ((hℓ.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun _ h => ⟨h.1,h.2⟩)
  obtain ⟨_,F,_,hF⟩ := albaneseTransport A (η := ρ) hV hD ht hs'
    (fun x t h => (ho _ h).2.1) (fun x t => p (ℓ (x,t))) Ω hp'
    (fun _ h _ h' => he _ (ht ⟨h,h'⟩)) (fun _ h _ h' => hc _ (ht ⟨h,h'⟩))
  filter_upwards [hV.mem_nhds hx'] with x h
  obtain ⟨hf,g,hg⟩ := hF x h 1 (right_mem_Icc.mpr zero_le_one)
  exact ⟨g,by rw [hg]; simpa only [ρ,ℓ,AffineMap.lineMap_apply_one,AffineMap.lineMap_apply_zero] using hf⟩

omit [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [IsManifold 𝓘(ℂ,Z) ∞ Y] in
private theorem pull_action_one (A : KernelGroup a G) (form : Forms n Y) :
    pull (A.act 1) form = form := by
  rw [show A.act 1 = 1 from bihol_ext A.one,pull_one]

omit [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [IsManifold 𝓘(ℂ,Z) ∞ Y] in
private theorem pull_action_mul (A : KernelGroup a G) (form : Forms n Y)
    (g h : G.carrier) :
    pull (A.act (g*h)) form = pull (A.act h) (pull (A.act g) form) := by
  rw [show A.act (g*h) = A.act g * A.act h from bihol_ext (A.mul g h),pull_mul]

/-- The orbit is exactly the smooth family component in the fixed class.
The assertion applies to nonintegral classes. -/
theorem smoothlyLinked_iff_albaneseOrbit [T2Space T] (A : KernelGroup a G)
    (ho : Kahler Ω) (r : ℝ)
    (hc : ∀ c : Patch n Y, ∀ x ∈ c.dom, scalar (Ω c) x = r) (v : Forms n Y) :
    SmoothlyLinked Ω v ↔ ∃ g, pull (A.act g) Ω = v := by
  let : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  constructor
  · rintro ⟨E,S,_,_,_,_,_,_,s,t,η,hη,hr,hs,ht,rfl,rfl⟩
    have localChange (u : S) : ∀ᶠ w in 𝓝 u, ∃ g, pull (A.act g) (η w) = η u := by
      let e := chartAt E u
      have hu : u ∈ e.source := mem_chart_source _ _
      have hm := radial_match A e.open_target (η ∘ e.symm) (hs u)
        (fun _ _ => hη _) (fun _ _ => hr _) (e u) (e.map_source hu)
      filter_upwards [e.open_source.mem_nhds hu,(e.continuousAt hu).tendsto.eventually hm]
        with w hw h
      simpa only [Function.comp_apply,e.left_inv hw,e.left_inv hu] using h
    let C := {u : S | ∃ g, pull (A.act g) (η u) = η t}
    have hop : IsOpen C := by
      apply isOpen_iff_mem_nhds.mpr
      rintro u ⟨g,eg⟩
      filter_upwards [localChange u] with w hw
      obtain ⟨k,ek⟩ := hw
      exact ⟨k*g,by rw [pull_action_mul,ek,eg]⟩
    have hcl : IsClosed C := by
      apply isOpen_compl_iff.mp
      apply isOpen_iff_mem_nhds.mpr
      intro u hu
      filter_upwards [localChange u] with w hw
      obtain ⟨k,ek⟩ := hw
      rintro ⟨g,eg⟩
      refine hu ⟨k⁻¹*g,?_⟩
      rw [pull_action_mul,← ek,← pull_action_mul A (η w) k k⁻¹,mul_inv_cancel,pull_action_one,eg]
    have hm : t ∈ C := ⟨1,pull_action_one A _⟩
    have hst : s ∈ connectedComponent t := by
      rw [← connectedComponent_eq ht]
      exact mem_connectedComponent
    exact (show IsClopen C from ⟨hcl,hop⟩).connectedComponent_subset hm hst
  · rintro ⟨g,rfl⟩
    let : ConnectedSpace G.carrier := A.connected
    let : FiniteDimensional ℝ G.model := FiniteDimensional.trans ℝ ℂ _
    have : IsManifold 𝓘(ℝ,G.model) ∞ G.carrier := by
      apply isManifold_of_contDiffOn
      intro e f he hf
      exact ((contDiffGroupoid ∞ 𝓘(ℂ,G.model)).compatible he hf).1.restrict_scalars ℝ
    obtain ⟨P,_,W,hb,_,_,_,_,_,⟨j,hj,_⟩,_⟩ := albaneseGeodesicOrbit A ho r hc
    refine ⟨G.model,G.carrier,inferInstance,inferInstance,inferInstance,inferInstance,
      inferInstance,inferInstance,1,g,(fun u => pull (A.act u) Ω),?_,
      (fun k => ⟨r,fun c x hx => hc (move (A.act k) c) x hx⟩),?_,?_,pull_action_one A _,rfl⟩
    · intro k
      have hv := (j (project (W.stabilizer Ω) k⁻¹)).property
      rw [hj,formOrbit_project,HolAction.orbit,hb,inv_inv] at hv
      exact hv
    · intro m c p hp
      let u := chartAt G.model m
      let g := u.symm p.1
      let v := fun t => u.symm t * g⁻¹
      let C := complexFrame G
      let d := move (A.act g) c
      have hv : v p.1 = 1 := mul_inv_cancel _
      have du : ContMDiffAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) ∞ u.symm p.1 :=
        (contMDiffOn_chart_symm (I := 𝓘(ℂ,G.model))).contMDiffAt (u.open_target.mem_nhds hp.1)
      have dv : ContMDiffAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) ∞ v p.1 := du.mul contMDiffAt_const
      have dc : ContMDiffAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) ∞ C.read (v p.1) := by
        rw [hv]
        let e := chartAt G.model (1 : G.carrier)
        have dh : ContMDiffAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) ∞ e 1 :=
          (contMDiffOn_chart (I := 𝓘(ℂ,G.model))).contMDiffAt
            (e.open_source.mem_nhds (mem_chart_source _ _))
        exact dh.sub contMDiffAt_const
      let q := fun x : G.model × Z => (C.read (v x.1),x.2)
      have dq : ContDiffAt ℝ ∞ q p :=
        (((contMDiffAt_iff_contDiffAt.mp (dc.comp p.1 dv)).restrict_scalars ℝ).comp p
          contDiffAt_fst).prodMk contDiffAt_snd
      have dg : ContDiffAt ℝ ∞ (fun x : G.model × Z =>
          pull (A.act (C.pt x.1)) Ω d x.2) (q p) := by
        simp only [q,hv,C.read_one]
        exact smooth_pull_at_one A.action ho d _ hp.2
      have ht : Tendsto (fun x : G.model × Z => v x.1) (𝓝 p) (𝓝 1) := by
        rw [← hv]
        exact dv.continuousAt.tendsto.comp continuousAt_fst
      apply ContDiffAt.contDiffWithinAt
      apply (dg.comp p dq).congr_of_eventuallyEq
      filter_upwards [ht.eventually C.pt_read] with x hx
      change pull (A.act (u.symm x.1)) Ω c x.2 =
        pull (A.act (C.pt (C.read (v x.1)))) Ω d x.2
      rw [show C.pt (C.read (v x.1)) = v x.1 from hx]
      have he : move (A.act (u.symm x.1)) c = move (A.act (v x.1)) d := by
        refine Patch.ext rfl ?_
        funext y
        exact (congrArg (fun a => (A.act a).e (c.param y))
          (inv_mul_cancel_right (u.symm x.1) g).symm).trans (A.mul (v x.1) g _)
      exact congrArg (fun a => Ω a x.2) he

    · rw [PreconnectedSpace.connectedComponent_eq_univ]
      exact mem_univ _

end ComplexFiberBundle.Geometry.Mabuchi.Albanese
end
