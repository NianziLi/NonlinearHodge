import Batteries.Tactic.OpenPrivate
import ComplexFiberBundle.Geometry.ChernConnections.AssociatedFiberwiseHolomorphicity

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426
open NzLean.RelativelyKahlerFibrations.Corollary427
open private frameInjective frameOnto frameCoordinate fiberMap
  from ComplexFiberBundle.Geometry.ChernConnections.AssociatedFiberwiseHolomorphicity

namespace ComplexFiberBundle.Geometry.KahlerFibrations.Coupling

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2400000

section Transfer

variable {E M N : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [TopologicalSpace N]

local notation "I" => 𝓘(ℂ,E)

/-- Transport of the complex atlas through the given homeomorphism.
On the source of each new chart, the chosen local inverse is the global inverse. -/
private theorem transfer_manifold (e : M ≃ₜ N) :
    letI : ChartedSpace E N := e.chartedSpace
    IsManifold I ∞ N ∧ MDifferentiable I I e ∧ MDifferentiable I I e.symm := by
  let : ChartedSpace E N := e.chartedSpace
  let a : N → M := e.surjective.hasRightInverse.choose
  let l := fun x => e.isLocalHomeomorph.localInverseAt (a x)
  have hchart (x : N) : chartAt E x = (l x).trans (chartAt E (a x)) := rfl
  have hleft (x : N) {z : N} (hz : z ∈ (l x).source) : l x z = e.symm z :=
    e.injective ((e.isLocalHomeomorph.apply_localInverseAt_of_mem hz).trans
      (e.apply_symm_apply _).symm)
  have hright (x : N) (u : E) : (chartAt E x).symm u = e ((chartAt E (a x)).symm u) := by
    rw [hchart,OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.trans_apply,show ⇑(l x).symm = e from
      e.isLocalHomeomorph.localInverseAt_symm _]
  have hsrc (x : N) {z : N} (hz : z ∈ (chartAt E x).source) :
      e.symm z ∈ (chartAt E (a x)).source ∧ chartAt E x z = chartAt E (a x) (e.symm z) := by
    rw [hchart,OpenPartialHomeomorph.trans_source] at hz
    rw [hchart,OpenPartialHomeomorph.trans_apply,← hleft x hz.1]
    exact ⟨hz.2,rfl⟩
  have htgt (x : N) {u : E} (hu : u ∈ (chartAt E x).target) :
      u ∈ (chartAt E (a x)).target := by
    rw [hchart] at hu
    exact hu.1
  have hman : IsManifold I ∞ N := by
    apply isManifold_of_contDiffOn
    rintro c d ⟨x,rfl⟩ ⟨y,rfl⟩
    have hc : ContDiffOn ℂ ∞ (fun u => chartAt E (a y) ((chartAt E (a x)).symm u))
        (((chartAt E (a x)).symm.trans (chartAt E (a y))).source) := by
      have hd := ((contDiffGroupoid ∞ I).compatible (chart_mem_atlas E (a x))
        (chart_mem_atlas E (a y))).1
      change ContDiffOn ℂ ∞ (fun u => chartAt E (a y) ((chartAt E (a x)).symm u))
        ((((chartAt E (a x)).symm.trans (chartAt E (a y))).source) ∩ range I) at hd
      exact hd.mono fun u hu => ⟨hu,u,rfl⟩
    have hlocal (u : E) (hu : u ∈ ((chartAt E x).symm.trans (chartAt E y)).source) :
        u ∈ ((chartAt E (a x)).symm.trans (chartAt E (a y))).source ∧
        chartAt E y ((chartAt E x).symm u) = chartAt E (a y) ((chartAt E (a x)).symm u) := by
      have h := hsrc y (z := (chartAt E x).symm u) hu.2
      rw [hright,e.symm_apply_apply] at h
      rw [hright]
      exact ⟨⟨htgt x hu.1,h.1⟩,h.2⟩
    refine (hc.mono ?_).congr ?_
    · exact fun u hu => (hlocal u hu.1).1
    · exact fun u hu => (hlocal u hu.1).2
  refine ⟨hman,?_,?_⟩
  · intro p
    let x := e p
    have hp : p ∈ (chartAt E (a x)).source := by
      simpa only [x,e.symm_apply_apply] using (hsrc x (mem_chart_source E x)).1
    have f : ContMDiffAt I I ∞ (chartAt E (a x)) p :=
      contMDiffOn_chart.contMDiffAt ((chartAt E _).open_source.mem_nhds hp)
    have ht : chartAt E (a x) p ∈ (chartAt E x).target := by
      have h := (chartAt E x).map_source (mem_chart_source E x)
      rw [(hsrc x (mem_chart_source E x)).2] at h
      simpa only [x,e.symm_apply_apply] using h
    have g : ContMDiffAt I I ∞ (chartAt E x).symm (chartAt E (a x) p) :=
      contMDiffOn_chart_symm.contMDiffAt ((chartAt E x).open_target.mem_nhds ht)
    apply ((g.comp p f).mdifferentiableAt (by simp)).congr_of_eventuallyEq
    filter_upwards [(chartAt E (a x)).open_source.mem_nhds hp] with z hz
    simp only [Function.comp_apply,hright,(chartAt E _).left_inv hz]
  · intro x
    have hx := mem_chart_source E x
    have f : ContMDiffAt I I ∞ (chartAt E x) x :=
      contMDiffOn_chart.contMDiffAt ((chartAt E x).open_source.mem_nhds hx)
    have ht := htgt x ((chartAt E x).map_source hx)
    have g : ContMDiffAt I I ∞ (chartAt E (a x)).symm (chartAt E x x) :=
      contMDiffOn_chart_symm.contMDiffAt ((chartAt E _).open_target.mem_nhds ht)
    apply ((g.comp x f).mdifferentiableAt (by simp)).congr_of_eventuallyEq
    filter_upwards [(chartAt E x).open_source.mem_nhds hx] with z hz
    simp only [Function.comp_apply,(hsrc x hz).2,(chartAt E _).left_inv (hsrc x hz).1]

end Transfer

variable {S H P Y X : ComplexManifold.{0}}
  [Group H.carrier] [MulAction H.carrier Y.carrier]
  {π : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier}
  (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)

local notation "IY" => 𝓘(ℂ,Y.model)

/-- A principal frame parametrizes the whole fiber with its subspace topology. -/
def frameHomeomorph (p : P.carrier) (s : S.carrier) (hp : π.proj p = s) :
    Y.carrier ≃ₜ {x : X.carrier // Q.f x = s} := by
  let j : Y.carrier → {x : X.carrier // Q.f x = s} :=
    fun y => ⟨Q.q (p,y),(Q.over _ _).trans hp⟩
  have hj : Function.Bijective j := by
    refine ⟨fun y z h => frameInjective Q p (congrArg Subtype.val h),?_⟩
    intro x
    obtain ⟨y,hy⟩ := frameOnto Q p x.val (x.property.trans hp.symm)
    exact ⟨y,Subtype.ext hy⟩
  let e := Equiv.ofBijective j hj
  refine ⟨e,(fiberMap Q.holQ p).continuous.subtype_mk _,continuous_iff_continuousAt.mpr ?_⟩
  intro x
  obtain ⟨y,rfl⟩ := e.surjective x
  obtain ⟨d,hd,_,he⟩ := (frameCoordinate Q p y).1
  have hv : ContinuousAt (Subtype.val : {x : X.carrier // Q.f x = s} → X.carrier) (e y) :=
    continuous_subtype_val.continuousAt
  change MDifferentiableAt 𝓘(ℂ,X.model) IY d (Subtype.val (e y)) at hd
  apply (hd.continuousAt.comp (f := Subtype.val) (x := e y) hv).congr
  filter_upwards [hv.tendsto.eventually he] with z hz
  change d z.val = e.symm z
  apply e.injective
  rw [e.apply_symm_apply]
  exact Subtype.ext (hz (z.property.trans hp.symm))

theorem frameHomeomorph_val (p : P.carrier) (s : S.carrier) (hp : π.proj p = s)
    (y : Y.carrier) : (frameHomeomorph Q p s hp y).val = Q.q (p,y) := rfl

/-- The complex atlas transported by any one frame works for every frame
above the same base point. The fiber inclusion is holomorphic. -/
theorem frame_biholomorphic (p₀ : P.carrier) (s : S.carrier) (hp₀ : π.proj p₀ = s) :
    letI : ChartedSpace Y.model {x : X.carrier // Q.f x = s} :=
      (frameHomeomorph Q p₀ s hp₀).chartedSpace
    IsManifold IY ∞ {x : X.carrier // Q.f x = s} ∧
    MDifferentiable IY 𝓘(ℂ,X.model)
      (Subtype.val : {x : X.carrier // Q.f x = s} → X.carrier) ∧
    ∀ (p : P.carrier) (hp : π.proj p = s),
      MDifferentiable IY IY (frameHomeomorph Q p s hp) ∧
      MDifferentiable IY IY (frameHomeomorph Q p s hp).symm := by
  let e := frameHomeomorph Q p₀ s hp₀
  let : ChartedSpace Y.model {x : X.carrier // Q.f x = s} := e.chartedSpace
  obtain ⟨hm,he,hi⟩ := transfer_manifold (E := Y.model) e
  refine ⟨hm,?_,?_⟩
  · have hv : (Subtype.val : {x : X.carrier // Q.f x = s} → X.carrier) =
        (fun y => Q.q (p₀,y)) ∘ e.symm := by
      funext x
      exact (congrArg Subtype.val (e.apply_symm_apply x)).symm
    rw [hv]
    exact (fiberMap Q.holQ p₀).comp hi
  · intro p hp
    obtain ⟨g,hg,_⟩ := π.torsor p₀ p (hp₀.trans hp.symm)
    have h (k : H.carrier) : MDifferentiable IY IY (fun y : Y.carrier => k • y) :=
      Q.actionHol.comp (mdifferentiable_const.prodMk mdifferentiable_id)
    have hforward (y : Y.carrier) : e (g • y) = frameHomeomorph Q p s hp y :=
      Subtype.ext ((Q.orbits p₀ _ p y).mpr ⟨g,hg.symm,rfl⟩)
    constructor
    · rw [show ⇑(frameHomeomorph Q p s hp) = e ∘ (fun y => g • y) from
        funext (fun y => (hforward y).symm)]
      exact he.comp (h g)
    · have hback : ⇑(frameHomeomorph Q p s hp).symm =
          (fun y => g⁻¹ • y) ∘ e.symm := by
        funext x
        apply (frameHomeomorph Q p s hp).injective
        rw [Homeomorph.apply_symm_apply,Function.comp_apply,← hforward,
          smul_inv_smul,Homeomorph.apply_symm_apply]
      rw [hback]
      exact (h g⁻¹).comp hi

end ComplexFiberBundle.Geometry.KahlerFibrations.Coupling
end
