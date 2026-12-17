import ComplexFiberBundle.Geometry.ChernConnections.PrincipalChernData
import ComplexFiberBundle.Geometry.ChernConnections.CompactActionKillingFields

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ChernConnection
open NzLean.RelativelyKahlerFibrations.Lemma426
open NzLean.RelativelyKahlerFibrations.Definition411

namespace ComplexFiberBundle.Geometry.ChernConnections.Assoc423

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

variable {S H P Y X : ComplexManifold.{0}}
  [Group H.carrier] [MulAction H.carrier Y.carrier]
  {K J D R : Type}
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [Group J] [TopologicalSpace J] [ChartedSpace K J]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace R] [ChartedSpace D R]
  {π : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier}
  {C : CompactLieInclusion H.model K H.carrier J}
  {i : ReductionAtlas π C D R}
  {Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier}

local notation "IS" => 𝓘(ℝ,S.model)
local notation "IX" => 𝓘(ℝ,X.model)
local notation "IY" => 𝓘(ℝ,Y.model)
local notation "IH" => 𝓘(ℝ,H.model)
local notation "IP" => 𝓘(ℝ,P.model)
local notation "IK" => 𝓘(ℝ,K)
local notation "IR" => 𝓘(ℝ,D)
local notation "JY" => 𝓘(ℂ,Y.model)

private theorem change_value (a b : ReducedFrame Q i) {s : S.carrier}
    (hs : s ∈ a.chart.base ∩ b.chart.base) {k : J}
    (hk : i.bundle.act (a.σ s,k) = b.σ s) (y : Y.carrier) :
    transition a.chart b.chart s y = C.hom k • y := by
  have he := (reduced_quotient_orbits Q i (a.σ s) (b.σ s) (C.hom k • y) y).mpr
    ⟨k,hk.symm,rfl⟩
  rw [transition_apply a.chart b.chart hs.1 hs.2]
  unfold rawChange
  rw [b.inv s hs.2,← he,← a.inv s hs.1,
    a.chart.map.right_inv ((a.chart.target_iff (s,C.hom k • y)).mpr hs.1)]

theorem reduced_action (a b : ReducedFrame Q i) {s : S.carrier}
    (hs : s ∈ a.chart.base ∩ b.chart.base) :
    ∃ k : J, ∀ y : Y.carrier, transition a.chart b.chart s y = C.hom k • y := by
  obtain ⟨k,hk,_⟩ := i.bundle.torsor (a.σ s) (b.σ s)
    ((a.section_eq s hs.1).trans (b.section_eq s hs.2).symm)
  exact ⟨k,change_value a b hs hk⟩

theorem reduced_hol (a b : ReducedFrame Q i) {s : S.carrier}
    (hs : s ∈ a.chart.base ∩ b.chart.base) :
    MDifferentiable JY JY (transition a.chart b.chart s) := by
  obtain ⟨k,hk⟩ := reduced_action a b hs
  rw [show ⇑(transition a.chart b.chart s) = fun y => C.hom k • y from funext hk]
  intro y
  have h : MDifferentiableAt JY ((𝓘(ℂ,H.model)).prod JY)
      (fun z : Y.carrier => (C.hom k,z)) y :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  exact (Q.actionHol (C.hom k,y)).comp y h

theorem reduced_isometry {m : KahlerMetric Y.model Y.carrier}
    (hm : IsometricAction C m) (a b : ReducedFrame Q i) {s : S.carrier}
    (hs : s ∈ a.chart.base ∩ b.chart.base) (y : Y.carrier) (u v : Y.model) :
    let g := transition a.chart b.chart s
    let d : Y.model →L[ℝ] Y.model := mfderiv IY IY g y
    m.tensor (g y) (d u) (d v) = m.tensor y u v := by
  obtain ⟨k,hk⟩ := reduced_action a b hs
  change m.tensor (transition a.chart b.chart s y)
    (tangentD ℝ Y.model Y.model (transition a.chart b.chart s) y u)
    (tangentD ℝ Y.model Y.model (transition a.chart b.chart s) y v) = _
  rw [show ⇑(transition a.chart b.chart s) = fun t => C.hom k • t from funext hk]
  exact hm k y u v

theorem reduced_change_germ (a b : ReducedFrame Q i) {s : S.carrier}
    (hs : s ∈ a.chart.base ∩ b.chart.base) :
    ∃ k : S.carrier → J, ContMDiffAt IS IK ∞ k s ∧
      ∀ᶠ t in 𝓝 s, i.bundle.act (a.σ t,k t) = b.σ t ∧
        ∀ y, transition a.chart b.chart t y = C.hom (k t) • y := by
  obtain ⟨O,σ,τ,ho,hso,_,ht⟩ := i.bundle.frames s
  let k := fun t => (τ (a.σ t))⁻¹ * τ (b.σ t)
  refine ⟨k,?_,?_⟩
  · have ha := a.smooth.contMDiffAt (a.open_base.mem_nhds hs.1)
    have hb := b.smooth.contMDiffAt (b.open_base.mem_nhds hs.2)
    have hu : ContMDiffAt IS IK ∞ (τ ∘ a.σ) s :=
      (ht (a.σ s) (by rw [a.section_eq s hs.1]; exact hso)).2.comp s ha
    have hv : ContMDiffAt IS IK ∞ (τ ∘ b.σ) s :=
      (ht (b.σ s) (by rw [b.section_eq s hs.2]; exact hso)).2.comp s hb
    exact (C.realMul _).comp s (((C.realInv _).comp s hu).prodMk hv)
  · filter_upwards [ho.mem_nhds hso, a.open_base.mem_nhds hs.1,
      b.open_base.mem_nhds hs.2] with t htO ha hb
    have eqA : i.bundle.act (σ t,τ (a.σ t)) = a.σ t := by
      have H := (ht (a.σ t) (by rw [a.section_eq t ha]; exact htO)).1
      rwa [a.section_eq t ha] at H
    have eqB : i.bundle.act (σ t,τ (b.σ t)) = b.σ t := by
      have H := (ht (b.σ t) (by rw [b.section_eq t hb]; exact htO)).1
      rwa [b.section_eq t hb] at H
    have hk : i.bundle.act (a.σ t,k t) = b.σ t := by
      calc
        _ = i.bundle.act (i.bundle.act (σ t,τ (a.σ t)),k t) := by rw [eqA]
        _ = _ := by rw [i.bundle.rightMul,show τ (a.σ t) * k t = τ (b.σ t) from
                      mul_inv_cancel_left _ _,eqB]
    exact ⟨hk,change_value a b ⟨ha,hb⟩ hk⟩

private theorem real_map {A B : ComplexManifold.{0}} {f : A.carrier → B.carrier}
    {x : A.carrier} (h : ContMDiffAt 𝓘(ℂ,A.model) 𝓘(ℂ,B.model) ∞ f x) :
    ContMDiffAt 𝓘(ℝ,A.model) 𝓘(ℝ,B.model) ∞ f x := by
  rw [contMDiffAt_iff] at h ⊢
  exact ⟨h.1,h.2.restrict_scalars ℝ⟩

theorem smooth_projection (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier) :
    ContMDiff IX IS ∞ Q.f := by
  intro x
  obtain ⟨p,y,hp,_,he⟩ := Q.sections x
  have hs : ContMDiffAt IP IS ∞ π.proj (p x) := real_map (π.regularProj _)
  apply (hs.comp x hp).congr_of_eventuallyEq
  filter_upwards [he] with z hz
  exact (congrArg Q.f hz.symm).trans (Q.over _ _)

theorem reduced_rightLog (a b : ReducedFrame Q i) {s : S.carrier}
    (hs : s ∈ a.chart.base ∩ b.chart.base) (v : S.model) :
    ∃ k : S.carrier → J, ContMDiffAt IS IK ∞ k s ∧
      (∀ᶠ t in 𝓝 s, i.bundle.act (a.σ t,k t) = b.σ t) ∧
      manifoldFiberRightLogDerivative (V := Y.model)
        (transition a.chart b.chart) s v =
        -tauK C Y (tangentD ℝ S.model K (fun t => k t * (k s)⁻¹) s v) := by
  obtain ⟨k,hk,h⟩ := reduced_change_germ a b hs
  refine ⟨k,hk,h.mono fun _ ht => ht.1,?_⟩
  let r := fun t => k t * (k s)⁻¹
  have hr : r s = 1 := mul_inv_cancel _
  have dr : MDifferentiableAt IS IK r s :=
    ((C.realMul _).comp s (hk.prodMk (contMDiffAt_const (c := (k s)⁻¹) (I' := IK)))).mdifferentiableAt
      (by simp)
  funext z
  obtain ⟨y,rfl⟩ := (transition a.chart b.chart s).surjective z
  rw [manifoldFiberRightLogDerivative_apply_image]
  let p := transition a.chart b.chart s y
  let orb := fun j : J => C.hom j • p
  have ho : ContMDiff IK IY ∞ orb :=
    (compact_action_smooth Q C).comp (contMDiff_id.prodMk contMDiff_const)
  have ge : (fun t => transition a.chart b.chart t y) =ᶠ[𝓝 s] orb ∘ r := by
    filter_upwards [h] with t ht
    change transition a.chart b.chart t y = C.hom (k t * (k s)⁻¹) •
      transition a.chart b.chart s y
    rw [ht.2,h.self_of_nhds.2,map_mul,map_inv,mul_smul,inv_smul_smul]
  have dd : tangentD ℝ S.model Y.model (fun t => transition a.chart b.chart t y) s v =
      tangentD ℝ K Y.model orb (r s) (tangentD ℝ S.model K r s v) := by
    have he := ge.mfderiv_eq (I := IS) (I' := IY)
    rw [mfderiv_comp s ((ho (r s)).mdifferentiableAt (by simp)) dr] at he
    exact congrArg (fun L : S.model →L[ℝ] Y.model => L v) he
  change tangentD ℝ S.model Y.model (fun t => transition a.chart b.chart t y) s v =
    -(-tangentD ℝ K Y.model orb 1 (tangentD ℝ S.model K r s v))
  rw [neg_neg,dd,hr]

theorem reduced_compatible (a b : ReducedFrame Q i) :
    CompatibleOn a.chart b.chart (LinearMap.range (tauK C Y)) := by
  intro s hs
  obtain ⟨k,hk⟩ := reduced_action a b hs
  refine ⟨push_tauK Q C k _ hk, ?_⟩
  intro v
  obtain ⟨l,_,_,he⟩ := reduced_rightLog a b hs v
  exact ⟨-tangentD ℝ S.model K (fun t => l t * (l s)⁻¹) s v, (map_neg _ _).trans he.symm⟩

private theorem real_inv (C : CompactLieInclusion H.model K H.carrier J) :
    ContMDiff IH IH ∞ (fun h : H.carrier => h⁻¹) := by
  let F : ComplexManifold.HolomorphicMap H H := ⟨_,C.complexInv⟩
  exact fun x => real_map (F.contMDiff_infty x)

private theorem same_representative
    (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    {p : P.carrier} {z w : Y.carrier} (h : Q.q (p,z) = Q.q (p,w)) : z = w := by
  obtain ⟨g,hg,hw⟩ := (Q.orbits p z p w).mp h
  obtain ⟨u,_,hu⟩ := π.torsor p p rfl
  have he : g = 1 := (hu g hg.symm).trans (hu 1 (π.rightOne p)).symm
  rw [hw,he,one_smul]

private theorem fiber_coordinate (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    {p : P.carrier} {x : X.carrier} (hp : π.proj p = Q.f x) :
    ∃ z : Y.carrier, Q.q (p,z) = x := by
  obtain ⟨t,y,_,_,he⟩ := Q.sections x
  have hb : π.proj p = π.proj (t x) :=
    hp.trans ((congrArg Q.f he.self_of_nhds.symm).trans (Q.over _ _))
  obtain ⟨g,hg,_⟩ := π.torsor p (t x) hb
  exact ⟨g • y x, ((Q.orbits p _ _ (y x)).mpr ⟨g,hg.symm,rfl⟩).trans he.self_of_nhds⟩

private theorem coord_formula
    (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    {σ : S.carrier → P.carrier} {τ : P.carrier → H.carrier}
    {p q : P.carrier} {t : S.carrier}
    (hp : π.act (σ t,τ p) = p) (hq : π.act (σ t,τ q) = q)
    {z y : Y.carrier} (he : Q.q (p,z) = Q.q (q,y)) :
    z = (τ p)⁻¹ • (τ q • y) := by
  have hu : Q.q (σ t,τ p • z) = Q.q (p,z) :=
    (Q.orbits _ _ _ _).mpr ⟨τ p,hp.symm,rfl⟩
  have hv : Q.q (σ t,τ q • y) = Q.q (q,y) :=
    (Q.orbits _ _ _ _).mpr ⟨τ q,hq.symm,rfl⟩
  have ht := same_representative Q (hu.trans (he.trans hv.symm))
  rw [← ht, inv_smul_smul]

private theorem smooth_coordinate
    (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (i : ReductionAtlas π C D R)
    {O : Set S.carrier} (ho : IsOpen O) {σ : S.carrier → R}
    (hs : ContMDiffOn IS IR ∞ σ O) (he : ∀ s ∈ O, i.bundle.proj (σ s) = s)
    (z : X.carrier → Y.carrier) (hz : ∀ x, Q.f x ∈ O → Q.q (i.inc (σ (Q.f x)),z x) = x)
    {x : X.carrier} (hx : Q.f x ∈ O) :
    ContMDiffAt IX IY ∞ z x := by
  obtain ⟨p,y,hp,hy,hq⟩ := Q.sections x
  obtain ⟨U,r,τ,hu,hxu,_,ht⟩ := π.frames (Q.f x)
  let a := fun w => i.inc (σ (Q.f w))
  have ha (w) (hw : Q.f w ∈ O) : π.proj (a w) = Q.f w :=
    (i.over _).trans (he _ hw)
  have hb (w) (hw : Q.q (p w,y w) = w) : π.proj (p w) = Q.f w :=
    (Q.over _ _).symm.trans (congrArg Q.f hw)
  have hf := smooth_projection Q x
  have da : ContMDiffAt IX IP ∞ a x :=
    (i.smooth _).comp x ((hs.contMDiffAt (ho.mem_nhds hx)).comp x hf)
  have dτa : ContMDiffAt IP IH ∞ τ (a x) :=
    real_map (ht _ ((ha x hx).symm ▸ hxu)).2
  have dτp : ContMDiffAt IP IH ∞ τ (p x) :=
    real_map (ht _ ((hb x hq.self_of_nhds).symm ▸ hxu)).2
  have da' : ContMDiffAt IX IH ∞ (fun w => (τ (a w))⁻¹) x :=
    (real_inv C _).comp x (dτa.comp x da)
  have dp' : ContMDiffAt IX IY ∞ (fun w => τ (p w) • y w) x :=
    (group_action_smooth Q _).comp x ((dτp.comp x hp).prodMk hy)
  have dd : ContMDiffAt IX IY ∞ (fun w => (τ (a w))⁻¹ • (τ (p w) • y w)) x :=
    (group_action_smooth Q _).comp x (da'.prodMk dp')
  apply dd.congr_of_eventuallyEq
  filter_upwards [hf.continuousAt (ho.mem_nhds hx),
    hf.continuousAt (hu.mem_nhds hxu),hq] with w hw hwU hqw
  have ee := (ht (a w) ((ha w hw).symm ▸ hwU)).1
  have ff := (ht (p w) ((hb w hqw).symm ▸ hwU)).1
  rw [ha w hw] at ee
  rw [hb w hqw] at ff
  exact coord_formula (τ := τ) (σ := r) Q ee ff ((hz w hw).trans hqw.symm)

theorem exists_reducedFrame
    (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (i : ReductionAtlas π C D R)
    {O : Set S.carrier} (ho : IsOpen O) {σ : S.carrier → R}
    (hs : ContMDiffOn IS IR ∞ σ O) (he : ∀ s ∈ O, i.bundle.proj (σ s) = s) :
    ∃ a : ReducedFrame Q i, a.chart.base = O ∧ a.σ = σ := by
  classical
  have hw : ∀ x, ∃ z : Y.carrier, Q.f x ∈ O → Q.q (i.inc (σ (Q.f x)),z) = x := by
    intro x
    by_cases hx : Q.f x ∈ O
    · obtain ⟨z,hz⟩ := fiber_coordinate Q ((i.over _).trans (he _ hx))
      exact ⟨z,fun _ => hz⟩
    · obtain ⟨_,y,_⟩ := Q.sections x
      exact ⟨y x, fun h => (hx h).elim⟩
  choose z hz using hw
  let F := fun x => (Q.f x,z x)
  let G := fun w : S.carrier × Y.carrier => Q.q (i.inc (σ w.1),w.2)
  have proj (w : S.carrier × Y.carrier) (hw : w.1 ∈ O) : Q.f (G w) = w.1 :=
    (Q.over _ _).trans ((i.over _).trans (he _ hw))
  have hF : ContMDiffOn IX (ModelWithCorners.prod IS IY) ∞ F (Q.f ⁻¹' O) := by
    intro x hx
    exact ((smooth_projection Q x).prodMk
      (smooth_coordinate Q i ho hs he z hz hx)).contMDiffWithinAt
  have hG : ContMDiffOn (ModelWithCorners.prod IS IY) IX ∞ G (Prod.fst ⁻¹' O) := by
    intro w hw
    have h₁ : ContMDiffAt (ModelWithCorners.prod IS IY) IS ∞ Prod.fst w := contMDiffAt_fst
    have h₂ : ContMDiffAt (ModelWithCorners.prod IS IY) IY ∞ Prod.snd w := contMDiffAt_snd
    have h₃ := (i.smooth _).comp w ((hs.contMDiffAt (ho.mem_nhds hw)).comp w h₁)
    exact ((Q.smoothQ _).comp w (h₃.prodMk h₂)).contMDiffWithinAt
  let e : OpenPartialHomeomorph X.carrier (S.carrier × Y.carrier) := {
    toFun := F
    invFun := G
    source := Q.f ⁻¹' O
    target := Prod.fst ⁻¹' O
    map_source' := fun _ hx => hx
    map_target' := fun w hw => show Q.f (G w) ∈ O from (proj w hw).symm ▸ hw
    left_inv' := fun x hx => hz x hx
    right_inv' := by
      intro w hw
      refine Prod.ext (proj w hw) ?_
      change z (G w) = w.2
      have hg := hz (G w) ((proj w hw).symm ▸ hw)
      rw [proj w hw] at hg
      exact same_representative Q hg
    open_source := ho.preimage (smooth_projection Q).continuous
    open_target := ho.preimage continuous_fst
    continuousOn_toFun := hF.continuousOn
    continuousOn_invFun := hG.continuousOn }
  let chart : FullUnitaryFrame (E := X.model) (B := S.model) (Y := Y.carrier)
      (V := Y.model) Q.f :=
    ⟨e,O,fun _ => Iff.rfl,fun _ => Iff.rfl,fun _ _ => rfl,hF,hG⟩
  exact ⟨⟨chart,ho,σ,hs,he,fun _ _ _ => rfl⟩,rfl,rfl⟩

theorem reduced_covers (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (i : ReductionAtlas π C D R) (s : S.carrier) :
    ∃ a : ReducedFrame Q i, s ∈ a.chart.base := by
  obtain ⟨O,σ,_,ho,hso,hs,_⟩ := i.bundle.frames s
  obtain ⟨a,ha,_⟩ := exists_reducedFrame Q i ho (σ := σ)
    (fun t ht => (hs t ht).2.1.contMDiffWithinAt) (fun t ht => (hs t ht).1)
  exact ⟨a,ha.symm ▸ hso⟩

end ComplexFiberBundle.Geometry.ChernConnections.Assoc423
end
