import NonlinearBKNMorphism.Geometry.Subfibrations.SubgroupSlice
import NonlinearBKNMorphism.Geometry.Subfibrations.ParallelFrame

/-!
# Local parallel frames on a principal reduction

In a parallel trivialization of the larger bundle, compose the local
representative of a section of the reduction with a transverse coordinate
for the subgroup. If the connection form restricts to its Lie algebra,
this composition has zero differential. The section therefore differs from
a constant fiber coordinate by a smooth subgroup-valued function.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry
open NzLean.ComplexGeometry.AssociatedBundle

namespace NonlinearBKNMorphism.Subfibrations.Associated

universe u

variable {S G H : ComplexManifold.{u}} {P E Q F : Type u}
    [Group G.carrier] [Group H.carrier]
    [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [NormedSpace ℝ H.model] [IsScalarTower ℝ ℂ H.model]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P] [ChartedSpace E P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Q] [ChartedSpace F Q]
    {A : Principal S H Q F} {D : Principal S G P E}


local instance reduceReal (T : ComplexManifold.{u})
    [NormedSpace ℝ T.model] [IsScalarTower ℝ ℂ T.model] :
    IsManifold 𝓘(ℝ,T.model) ∞ T.carrier := realAtlasOfComplex _ _

local instance reduceFinite (T : ComplexManifold.{u})
    [NormedSpace ℝ T.model] [IsScalarTower ℝ ℂ T.model] :
    FiniteDimensional ℝ T.model := Module.Finite.trans ℂ T.model

local notation "B" => 𝓘(ℝ,S.model)
local notation "J" => 𝓘(ℝ,E)
local notation "K" => 𝓘(ℝ,G.model)
local notation "L" => 𝓘(ℝ,H.model)
local notation "M" => 𝓘(ℝ,F)

namespace Reduction

variable (R : Reduction A D) (Ω : PrincipalConnection D) {s : S.carrier}

theorem groupSmooth : ContMDiff L K ∞ R.group :=
  smooth_of_complex (holomorphic_smooth R.hol)

def Parallel (c : Frame A s) : Prop :=
  ∀ t ∈ c.dom, ∀ v : S.model,
    Ω.omega (R.map (c.sec t)) (mfderiv B J (R.map ∘ c.sec) t v) = 0


theorem groupSmooth_lift (hι : Function.Injective R.group)
    (k : S.carrier → H.carrier) (t : S.carrier) (hk : ContinuousAt k t)
    (hs : ContMDiffAt B K ∞ (R.group ∘ k) t) :
    ContMDiffAt B L ∞ k t := by
  let _ := groupLie A
  let _ := groupLie D
  have hi : Function.Injective (mfderiv L K R.group (k t)) := by
    apply Coupling.Associated.injective_mfderiv_hom R.group hι
      (R.groupSmooth.mdifferentiable (by simp))
    intro h
    exact (show ContMDiff K K ∞ (fun y => R.group h * y) from
      contMDiff_const.mul contMDiff_id).mdifferentiable (by simp)
  obtain ⟨g,hg,he⟩ := Graphs.Immersed.leftInverse (R.groupSmooth (k t)) hi
  exact (hg.comp t hs).congr_of_eventuallyEq (hk.tendsto.eventually he.symm)

theorem transverse_zero (hΩ : R.Preserves Ω)
    (c : Frame A s) (d : Frame D s) (hd : ParallelFrame D Ω d)
    (b : G.carrier → G.carrier) (t : S.carrier) (ht : t ∈ c.dom) (ht' : t ∈ d.dom)
    (hb : MDifferentiableAt K K b (d.coord (R.map (c.sec t))))
    (hi : ∀ᶠ k in 𝓝 (1:H.carrier),
      b (d.coord (R.map (c.sec t)) * R.group k) = b (d.coord (R.map (c.sec t)))) :
    mfderiv B K ((b ∘ d.coord) ∘ (R.map ∘ c.sec)) t = 0 := by
  have hc := (c.smooth_sec.contMDiffAt (c.open_dom.mem_nhds ht)).mdifferentiableAt (by simp)
  have hm := (R.smooth (c.sec t)).mdifferentiableAt (by simp)
  have hp : D.proj (R.map (c.sec t)) ∈ d.dom := by rw [R.over,c.over _ ht]; exact ht'
  have hz := (coord_smooth D d _ hp).mdifferentiableAt (by simp)
  have h₀ := mfderiv_comp t (hb.comp _ hz) (hm.comp _ hc)
  apply ContinuousLinearMap.ext
  intro v
  refine (DFunLike.congr_fun h₀ v).trans ?_
  obtain ⟨a,ha⟩ := hΩ (c.sec t) (mfderiv B M c.sec t v)
  have h₁ := (real_mfderiv_complex (R.hol 1)
    (R.groupSmooth.mdifferentiable (by simp) 1) a).trans ha
  have h₂ : mfderiv L K R.group 1 a =
      Ω.omega (R.map (c.sec t)) (mfderiv B J (R.map ∘ c.sec) t v) :=
    h₁.trans (congrArg (Ω.omega (R.map (c.sec t))) (DFunLike.congr_fun
      (mfderiv_comp t hm hc).symm v))
  exact invariant_coordinate D Ω d R.group (R.groupSmooth.mdifferentiable (by simp))
    hd _ hp b hb hi _ a h₂


theorem coordinate_smooth (c : Frame A s) (d : Frame D s)
    (t : S.carrier) (ht : t ∈ c.dom) (ht' : t ∈ d.dom) :
    ContMDiffAt B K ∞ (d.coord ∘ (R.map ∘ c.sec)) t := by
  have hp : D.proj (R.map (c.sec t)) ∈ d.dom := by rw [R.over,c.over _ ht]; exact ht'
  exact (coord_smooth D d _ hp).comp t
    ((R.smooth _).comp t (c.smooth_sec.contMDiffAt (c.open_dom.mem_nhds ht)))

theorem local_factorization (hι : Function.Injective R.group) (hΩ : R.Preserves Ω)
    (c : Frame A s) (d : Frame D s) (hd : ParallelFrame D Ω d) :
    ∃ g : G.carrier, ∃ k : S.carrier → H.carrier,
      ∀ᶠ t in 𝓝 s, ContMDiffAt B L ∞ k t ∧
        d.coord (R.map (c.sec t)) = g * R.group (k t) := by
  let _ := groupLie D
  let _ := groupLie A
  let y := d.coord ∘ (R.map ∘ c.sec)
  have hy : ContMDiffAt B K ∞ y s := R.coordinate_smooth c d s c.mem d.mem
  obtain ⟨b,h,hb,_,hr⟩ := subgroup_slice R.group R.groupSmooth hι (y s)
  have hf := hy.continuousAt.tendsto.eventually hr
  have hc : ∀ᶠ t in 𝓝 s, b (y t) = y s := by
    have hz : ∀ᶠ t in 𝓝 s, MDifferentiableAt B K (b ∘ y) t ∧
        mfderiv B K (b ∘ y) t = 0 := by
      filter_upwards [hf,c.open_dom.eventually_mem c.mem,d.open_dom.eventually_mem d.mem]
        with t ht h₁ h₂
      have h₃ := ht.1.mdifferentiableAt one_ne_zero
      exact ⟨h₃.comp t ((R.coordinate_smooth c d t h₁ h₂).mdifferentiableAt (by simp)),
        R.transverse_zero Ω hΩ c d hd b t h₁ h₂ h₃ ht.2.2.2⟩
    exact (near_constant hz).mono fun _ hw => hw.trans hb
  refine ⟨y s,h ∘ y,?_⟩
  have he : ∀ᶠ t in 𝓝 s, y t = y s * R.group (h (y t)) := by
    filter_upwards [hf,hc] with t ht ht'
    exact ht.2.2.1.symm.trans (congrArg (fun z => z * R.group (h (y t))) ht')
  filter_upwards [hf,he,eventually_eventually_nhds.mpr he,
    c.open_dom.eventually_mem c.mem,d.open_dom.eventually_mem d.mem] with t ht he' hw h₁ h₂
  refine ⟨R.groupSmooth_lift hι _ t
    (ht.2.1.continuousAt.comp (R.coordinate_smooth c d t h₁ h₂).continuousAt) ?_,he'⟩
  have hm : ContMDiffAt B K ∞ (fun z => (y s)⁻¹ * y z) t :=
    contMDiffAt_const.mul (R.coordinate_smooth c d t h₁ h₂)
  apply hm.congr_of_eventuallyEq
  filter_upwards [hw] with z hz
  exact (inv_mul_cancel_left (y s) _).symm.trans (congrArg (fun g => (y s)⁻¹ * g) hz.symm)


/-- A parallel frame of the larger bundle and a smooth frame of the
reduction suffice to construct a local parallel frame of the reduction. -/
theorem parallel_exists (hι : Function.Injective R.group) (hΩ : R.Preserves Ω)
    (c : Frame A s) (d : Frame D s) (hd : ParallelFrame D Ω d) :
    ∃ r : Frame A s, R.Parallel Ω r := by
  let _ := groupLie A
  obtain ⟨g,k,hk⟩ := R.local_factorization Ω hι hΩ c d hd
  have h : ∀ᶠ t in 𝓝 s, (t ∈ c.dom ∧ t ∈ d.dom) ∧ ContMDiffAt B L ∞ k t ∧
        d.coord (R.map (c.sec t)) = g * R.group (k t) :=
    ((c.open_dom.eventually_mem c.mem).and (d.open_dom.eventually_mem d.mem)).and hk
  obtain ⟨U,hU,ho,hs⟩ := mem_nhds_iff.mp h
  have hc' : U ⊆ c.dom := fun _ hu => (hU hu).1.1
  have hk' : ContMDiffOn B L ∞ k U := fun _ hu => (hU hu).2.1.contMDiffWithinAt
  let r := changeFrame A c ho hs hc' (fun t => (k t)⁻¹) hk'.inv
  have he (t : S.carrier) (ht : t ∈ U) :
      R.map (r.sec t) = D.right (d.sec t) g := by
    have ht' := (hU ht).1
    have hp : D.proj (R.map (c.sec t)) = t := (R.over _).trans (c.over t ht'.1)
    have hr := d.recover (R.map (c.sec t)) (hp.symm ▸ ht'.2)
    rw [hp,(hU ht).2.2,← D.right_mul] at hr
    change R.map (A.right (c.sec t) (k t)⁻¹) = _
    rw [R.equivariant,map_inv]
    exact (congrArg (fun p => D.right p (R.group (k t))⁻¹) hr.symm).trans
      (by rw [D.right_mul,mul_inv_cancel,D.right_one])
  refine ⟨r,?_⟩
  intro t ht v
  have hh : R.map ∘ r.sec =ᶠ[𝓝 t] (fun z => D.right (d.sec z) g) := by
    filter_upwards [ho.eventually_mem ht] with z hz
    exact he z hz
  let f := fun z => D.right (d.sec z) g
  have hm : (show S.model →L[ℝ] E from mfderiv B J (R.map ∘ r.sec) t) =
      mfderiv B J f t := hh.mfderiv_eq
  have hw : (show E →L[ℝ] G.model from Ω.omega (R.map (r.sec t))) =
      Ω.omega (f t) := by rw [he t ht]
  exact (congrArg (fun l : E →L[ℝ] G.model =>
    l (mfderiv B J (R.map ∘ r.sec) t v)) hw).trans
      ((congrArg (Ω.omega (f t)) (DFunLike.congr_fun hm v)).trans
        (parallel_right D Ω d hd t (hU ht).1.2 g v))

theorem parallel_frames (hι : Function.Injective R.group) (hΩ : R.Preserves Ω)
    (hf : FlatPrincipal D Ω) :
    ∃ c : ∀ s, Frame A s, ∀ s, R.Parallel Ω (c s) := by
  have h (s : S.carrier) : ∃ r : Frame A s, R.Parallel Ω r := by
    obtain ⟨d,hd⟩ := hf s
    exact R.parallel_exists Ω hι hΩ (A.charts s).some d hd
  exact ⟨fun s => (h s).choose,fun s => (h s).choose_spec⟩


theorem parallel_local {t : S.carrier} (c : Frame A t) (d : Frame D s)
    (hc : R.Parallel Ω c) (hd : ParallelFrame D Ω d) (hs : s ∈ c.dom) :
    ∀ᶠ z in 𝓝 s, d.coord (R.map (c.sec z)) = d.coord (R.map (c.sec s)) := by
  apply near_constant (E := S.model) (F := G.model) (f := d.coord ∘ (R.map ∘ c.sec))
  filter_upwards [c.open_dom.eventually_mem hs,d.open_dom.eventually_mem d.mem] with z hz hz'
  have hp : D.proj (R.map (c.sec z)) ∈ d.dom := by rw [R.over,c.over _ hz]; exact hz'
  have h₁ := (coord_smooth D d _ hp).mdifferentiableAt (by simp)
  have h₂ := ((R.smooth (c.sec z)).mdifferentiableAt (by simp)).comp z
    ((c.smooth_sec.contMDiffAt (c.open_dom.mem_nhds hz)).mdifferentiableAt (by simp))
  refine ⟨h₁.comp z h₂,ContinuousLinearMap.ext fun v => ?_⟩
  exact (DFunLike.congr_fun (mfderiv_comp z h₁ h₂) v).trans
    (parallel_coordinate D Ω d hd _ hp _ (hc z hz v))

theorem parallel_change (hι : Function.Injective R.group) (hf : FlatPrincipal D Ω)
    {u t : S.carrier} (c : Frame A u) (e : Frame A t)
    (hc : R.Parallel Ω c) (he : R.Parallel Ω e) (hs : s ∈ c.dom ∩ e.dom) :
    ∀ᶠ z in 𝓝 s, e.coord (c.sec z) = e.coord (c.sec s) := by
  obtain ⟨d,hd⟩ := hf s
  have h (z : S.carrier) (hz : z ∈ c.dom) (hz' : z ∈ e.dom) (hz'' : z ∈ d.dom) :
      d.coord (R.map (e.sec z)) * R.group (e.coord (c.sec z)) =
        d.coord (R.map (c.sec z)) := by
    have hp : D.proj (R.map (e.sec z)) ∈ d.dom := by rw [R.over,e.over _ hz']; exact hz''
    have hr := e.recover (c.sec z) (by rw [c.over z hz]; exact hz')
    rw [c.over z hz] at hr
    rw [← coord_right D d (R.map (e.sec z)) hp,← R.equivariant,hr]
  filter_upwards [R.parallel_local Ω c d hc hd hs.1,R.parallel_local Ω e d he hd hs.2,
    c.open_dom.eventually_mem hs.1,e.open_dom.eventually_mem hs.2,
    d.open_dom.eventually_mem d.mem] with z h₁ h₂ h₃ h₄ h₅
  have hw := h z h₃ h₄ h₅
  rw [h₁,h₂] at hw
  exact hι (mul_left_cancel (hw.trans (h s hs.1 hs.2 d.mem).symm))

theorem parallel_holomorphic (hι : Function.Injective R.group) (hf : FlatPrincipal D Ω)
    (c : ∀ s, Frame A s) (hc : ∀ s, R.Parallel Ω (c s)) :
    ∀ u t, MDifferentiableOn 𝓘(ℂ,S.model) 𝓘(ℂ,H.model)
      ((c t).coord ∘ (c u).sec) ((c u).dom ∩ (c t).dom) := by
  intro u t s hs
  have he : (c t).coord ∘ (c u).sec =ᶠ[𝓝 s] (fun _ => (c t).coord ((c u).sec s)) :=
    R.parallel_change Ω hι hf _ _ (hc u) (hc t) hs
  exact (mdifferentiableAt_const.congr_of_eventuallyEq he).mdifferentiableWithinAt



theorem parallel_adapted {c : Frame A s} (hc : R.Parallel Ω c) :
    ParallelFrame D Ω (R.adapted c) :=
  fun t ht v => hc t ht.1 v

namespace StableFiber

variable {R} {Z Y : ComplexManifold.{u}} [MulAction G.carrier Y.carrier]
    [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model]
    [NormedSpace ℝ Z.model] [IsScalarTower ℝ ℂ Z.model]
    [ConnectedSpace Z.carrier] (i : R.StableFiber Z Y)

/-- Proposition 5.19. The only connection inputs are local flatness of
the ambient principal bundle and restriction of its form to the reduction.
The parallel charts on the reduction and the descended Ehresmann connection
are constructed, with the product splitting on every parallel chart. -/
theorem flatSubfibration (ha : HolomorphicAction G Y)
    (hι : Function.Injective R.group) (hf : FlatPrincipal D Ω) (hΩ : R.Preserves Ω) :
    ∃ c : ∀ s, Frame A s, ∃ hc : ∀ s, R.Parallel Ω (c s),
    let _ := i.action
    let _ : Nonempty Y.carrier := ⟨i.incl (Classical.arbitrary Z.carrier)⟩
    let C := i.source ha c
    let _ : C.Holomorphic := ⟨R.parallel_holomorphic Ω hι hf c hc⟩
    let T := R.ambient C ha
    let fam := i.fiberMap.family C ha i.immersion
    Topology.IsClosedEmbedding fam.u ∧
    MDifferentiable 𝓘(ℂ,S.model × Z.model) 𝓘(ℂ,S.model × Y.model) fam.u ∧
    Module.finrank ℂ (S.model × Z.model) =
      Module.finrank ℂ S.model + Module.finrank ℂ Z.model ∧
    Module.finrank ℂ Z.model ≤ Module.finrank ℂ Y.model ∧
    (∀ s z, fam.u (C.includeFiber s z) = T.includeFiber s (i.incl z)) ∧
    (Module.finrank ℂ Z.model = 0 → ∃ e : C.Space ≃ₜ S.carrier,
      (e : C.Space → S.carrier) = C.proj ∧
      MDifferentiable 𝓘(ℂ,S.model × Z.model) 𝓘(ℂ,S.model) e ∧
      MDifferentiable 𝓘(ℂ,S.model) 𝓘(ℂ,S.model × Z.model) e.symm) ∧
    (∀ (s : S.carrier) (x : T.Space), x ∈ (T.product s).source →
      ∀ v : S.model, T.velocity ℝ s x ((T.connection Ω).lift x v) = (v,0)) ∧
    fam.IsFlat (T.splitting Ω) := by
  obtain ⟨c,hc⟩ := R.parallel_frames Ω hι hΩ hf
  let _ := i.action
  let _ : Nonempty Y.carrier := ⟨i.incl (Classical.arbitrary Z.carrier)⟩
  let C := i.source ha c
  let hh := R.parallel_holomorphic Ω hι hf c hc
  let _ : C.Holomorphic := ⟨hh⟩
  let T := R.ambient C ha
  obtain ⟨h₁,h₂,h₃,h₄,h₅,_,h₇⟩ := i.subfibration ha c hh
  exact ⟨c,hc,h₁,i.fiberMap.differentiable C ha ℂ i.hol,h₂,h₃,h₄,h₅,
    fun s => T.parallel_velocity Ω s (R.parallel_adapted Ω (hc s)),h₇ Ω hΩ⟩

end StableFiber
end Reduction
end NonlinearBKNMorphism.Subfibrations.Associated
