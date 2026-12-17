import ComplexFiberBundle.Geometry.ChernConnections.EqualityOfInducedConnections
import ComplexFiberBundle.Geometry.FlatBundles.FlatBundleIsomorphism
import ComplexFiberBundle.Geometry.Suspension.SuspensionMaps
import ComplexFiberBundle.Geometry.Suspension.SuspensionAtlasCore

noncomputable section

open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Suspension
open Filter Topology Set TopologicalSpace
open NzLean.NonlinearHarmonicMetrics.Lemma511
open NzLean.RelativelyKahlerFibrations.Lemma426
open scoped ContDiff Manifold

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 250000

variable (S H : ComplexManifold.{0}) [Group H.carrier] [IsTopologicalGroup H.carrier]
    [LieGroup 𝓘(ℂ,H.model) ⊤ H.carrier] {Γ D : Type} [Group Γ] [TopologicalSpace Γ]
    [DiscreteTopology Γ] [TopologicalSpace D] [MulAction Γ D]
    (ρ : Γ →* H.carrier) (π : D → S.carrier) (inv : ∀ γ : Γ, ∀ d, π (γ • d) = π d)
    (hp : Continuous π) (A : DeckAtlas π inv)

/-- The total space of the flat principal bundle with its suspension atlas. -/
abbrev flatPrincipal : ComplexManifold.{0} := by
  letI : MulAction Γ H.carrier := MulAction.compHom H.carrier ρ
  letI : ContinuousConstSMul Γ H.carrier := ⟨fun _ => continuous_const.mul continuous_id⟩
  exact A.complexManifold (M:=S) (N:=H) π inv hp
    (fun g => (contMDiff_const (c:=ρ g)).mul contMDiff_id)

local notation "𝒫" => flatPrincipal S H ρ π inv hp A
local notation "pproj" => pProj ρ π inv
local notation "IS" => 𝓘(ℂ,S.model)
local notation "IH" => 𝓘(ℂ,H.model)
local notation "IP" => 𝓘(ℂ,ComplexManifold.model 𝒫)
local notation "IB" => ModelWithCorners.prod IS IH

private def principalChart (s : S.carrier) :
    OpenPartialHomeomorph (𝒫).carrier (S.carrier × H.carrier) := by
  let : MulAction Γ H.carrier := MulAction.compHom H.carrier ρ
  let : ContinuousConstSMul Γ H.carrier := ⟨fun _ => continuous_const.mul continuous_id⟩
  exact A.productChart (Y:=H.carrier) π inv hp s

local notation "χ" => principalChart S H ρ π inv hp A

private theorem src (s : S.carrier) (p : (𝒫).carrier) :
    p ∈ (χ s).source ↔ pproj p ∈ A.domain s := by
  let : MulAction Γ H.carrier := MulAction.compHom H.carrier ρ
  let : ContinuousConstSMul Γ H.carrier := ⟨fun _ => continuous_const.mul continuous_id⟩
  exact (trivialization (Y:=H.carrier) π inv (A.chart s) hp (A.domain s).isOpen
    ⟨s,A.mem s⟩).mem_source

private theorem tgt (s t : S.carrier) (h : t ∈ A.domain s) (g : H.carrier) :
    (t,g) ∈ (χ s).target := by
  let : MulAction Γ H.carrier := MulAction.compHom H.carrier ρ
  let : ContinuousConstSMul Γ H.carrier := ⟨fun _ => continuous_const.mul continuous_id⟩
  exact (trivialization (Y:=H.carrier) π inv (A.chart s) hp (A.domain s).isOpen
    ⟨s,A.mem s⟩).mem_target.mpr h

private theorem write_rep (s t : S.carrier) (h : t ∈ A.domain s) (g : H.carrier) :
    (χ s).symm (t,g) = pRep ρ (A.unitPoint s t h) g := by
  let : MulAction Γ H.carrier := MulAction.compHom H.carrier ρ
  let : ContinuousConstSMul Γ H.carrier := ⟨fun _ => continuous_const.mul continuous_id⟩
  exact trivialization_symm_product (O:=A.domain s) π inv (A.chart s) hp ⟨s,A.mem s⟩ ⟨t,h⟩ g

private theorem chart_rep (s : S.carrier) (d : D) (h : π d ∈ A.domain s) (g : H.carrier) :
    χ s (pRep ρ d g) = (π d,(ρ (A.sheet s d))⁻¹ * g) := by
  have eq : pRep ρ d g = (χ s).symm (π d,(ρ (A.sheet s d))⁻¹ * g) := by
    rw [write_rep S H ρ π inv hp A _ _ h]
    apply Quotient.sound
    refine ⟨A.sheet s d, Prod.ext (A.sheet_smul_unitPoint s d h) ?_⟩
    exact mul_inv_cancel_left _ _
  rw [eq, (χ s).right_inv (tgt S H ρ π inv hp A _ _ h _)]

private theorem chart_move (s : S.carrier) (p : (𝒫).carrier) (h : pproj p ∈ A.domain s)
    (g : H.carrier) :
    χ s (moveP ρ p g) = (pproj p, (χ s p).2 * g) := by
  induction p using Quotient.inductionOn with
  | h z =>
    change χ s (pRep ρ z.1 (z.2 * g)) = (π z.1,(χ s (pRep ρ z.1 z.2)).2 * g)
    rw [chart_rep S H ρ π inv hp A s z.1 h, chart_rep S H ρ π inv hp A s z.1 h]
    exact Prod.ext rfl (mul_assoc _ _ _).symm

private theorem chart_smooth_center (p : (𝒫).carrier) :
    ContMDiffAt IP IB ⊤ (χ (pproj p)) p := by
  let : MulAction Γ H.carrier := MulAction.compHom H.carrier ρ
  let : ContinuousConstSMul Γ H.carrier := ⟨fun _ => continuous_const.mul continuous_id⟩
  let : ChartedSpace (S.model × H.model) (𝒫).carrier := (𝒫).charted
  change ContMDiffAt 𝓘(ℂ,S.model × H.model) IB ⊤ (χ (pproj p)) p
  rw [modelWithCornersSelf_prod]
  exact A.contMDiffAt_productChart (B:=S.model) (V:=H.model) π inv hp p

private theorem chart_symm_smooth_center (p : (𝒫).carrier) :
    ContMDiffAt IB IP ⊤ (χ (pproj p)).symm (χ (pproj p) p) := by
  let : MulAction Γ H.carrier := MulAction.compHom H.carrier ρ
  let : ContinuousConstSMul Γ H.carrier := ⟨fun _ => continuous_const.mul continuous_id⟩
  let : ChartedSpace (S.model × H.model) (𝒫).carrier := (𝒫).charted
  change ContMDiffAt IB 𝓘(ℂ,S.model × H.model) ⊤ (χ (pproj p)).symm (χ (pproj p) p)
  rw [modelWithCornersSelf_prod]
  exact A.contMDiffAt_productChart_symm (B:=S.model) (V:=H.model) π inv hp p

private theorem chart_smooth (s : S.carrier) (p : (𝒫).carrier) (h : pproj p ∈ A.domain s) :
    ContMDiffAt IP IB ⊤ (χ s) p := by
  let : MulAction Γ H.carrier := MulAction.compHom H.carrier ρ
  let : ContinuousConstSMul Γ H.carrier := ⟨fun _ => continuous_const.mul continuous_id⟩
  let c := χ (pproj p)
  let F := c.symm.trans (χ s)
  have sm : ContMDiffOn IB IB ⊤ F F.source :=
    contMDiffOn_changeChart (B:=S.model) (V:=H.model) (O:=A.domain s)
      (J:=A.domain (pproj p)) π inv (A.chart s) (A.chart (pproj p)) hp
      ⟨s,A.mem s⟩ ⟨_,A.mem _⟩ (fun g => (contMDiff_const (c:=ρ g)).mul contMDiff_id)
  have hc : p ∈ c.source := (src S H ρ π inv hp A _ _).mpr (A.mem _)
  have hF : c p ∈ F.source :=
    ⟨c.map_source hc, by change c.symm (c p) ∈ (χ s).source; rw [c.left_inv hc]; exact (src S H ρ π inv hp A _ _).mpr h⟩
  apply ((sm.contMDiffAt (F.open_source.mem_nhds hF)).comp p
    (chart_smooth_center S H ρ π inv hp A p)).congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hc] with q hq
  exact congrArg (χ s) (c.left_inv hq).symm


theorem flatPrincipal_section (U : Set S.carrier) (σ : S.carrier → D)
    (hU : IsOpen U) (hσ : ContinuousOn σ U) (hπ : ∀ z ∈ U, π (σ z) = z)
    (s : S.carrier) (hs : s ∈ U) :
    ContMDiffAt (M':=(𝒫).carrier) IS IP ∞ (fun z => pRep ρ (σ z) 1 : S.carrier → (𝒫).carrier) s := by
  let p : (𝒫).carrier := pRep ρ (σ s) 1
  let a := A.sheet s (σ s)
  have hm : π (σ s) ∈ A.domain s := (hπ s hs).symm ▸ A.mem s
  have he : pproj p = s := hπ s hs
  have hinv := chart_symm_smooth_center S H ρ π inv hp A p
  rw [he] at hinv
  have eq : χ s p = (s, (ρ a)⁻¹ * 1) :=
    (chart_rep S H ρ π inv hp A s _ hm 1).trans (Prod.ext (hπ s hs) rfl)
  rw [eq] at hinv
  have hpair : ContMDiffAt IS IB ⊤ (fun z => (z,(ρ a)⁻¹ * 1)) s :=
    contMDiffAt_id.prodMk contMDiffAt_const
  apply ((hinv.comp s hpair).of_le (by simp)).congr_of_eventuallyEq
  let W := π ⁻¹' (A.domain s : Set S.carrier)
  let V : Set W := {d | ((A.chart s).product d).2 = a}
  have hw : IsOpen W := (A.domain s).isOpen.preimage hp
  have hv : IsOpen V := (isOpen_discrete ({a} : Set Γ)).preimage
    ((A.chart s).product.continuous.snd)
  have ho := hw.isOpenEmbedding_subtypeVal.isOpenMap V hv
  have mem : σ s ∈ Subtype.val '' V := ⟨⟨σ s,hm⟩,(A.sheet_on s _ hm).symm,rfl⟩
  filter_upwards [hU.mem_nhds hs, (hσ.continuousAt (hU.mem_nhds hs)) (ho.mem_nhds mem)]
    with t ht hnt
  obtain ⟨d,hd,ed⟩ := hnt
  have ht' : π (σ t) ∈ A.domain s := ed ▸ d.property
  have hsht : A.sheet s (σ t) = a := by
    rw [← ed]
    exact (A.sheet_on s _ d.property).trans hd
  have hh := chart_rep S H ρ π inv hp A s _ ht' 1
  rw [hsht, hπ t ht] at hh
  change pRep ρ (σ t) 1 = (χ s).symm (t, (ρ a)⁻¹ * 1)
  rw [← hh]
  exact ((χ s).left_inv ((src S H ρ π inv hp A s (pRep ρ (σ t) 1)).mpr ht')).symm

private theorem proj_smooth :
    ContMDiff (M:=(𝒫).carrier) IP IS ∞ (pproj : (𝒫).carrier → S.carrier) := by
  let : MulAction Γ H.carrier := MulAction.compHom H.carrier ρ
  let : ContinuousConstSMul Γ H.carrier := ⟨fun _ => continuous_const.mul continuous_id⟩
  let : ChartedSpace (S.model × H.model) (𝒫).carrier := (𝒫).charted
  change ContMDiff (M:=(𝒫).carrier) 𝓘(ℂ,S.model × H.model) IS ∞ (pproj : (𝒫).carrier → S.carrier)
  rw [modelWithCornersSelf_prod]
  let : ChartedSpace (ModelProd S.model H.model) (Total Γ D H.carrier) :=
    A.complexChartedSpace (Y:=H.carrier) π inv hp
  exact (A.contMDiff_project (B:=S.model) (V:=H.model) (Y:=H.carrier) π inv hp).of_le
    (by simp)

private theorem proj_move (p : (𝒫).carrier) (g : H.carrier) :
    pproj (moveP ρ p g) = pproj p := pProj_move ρ π inv p g

private theorem act_unit (p : (𝒫).carrier) :
    (moveP ρ p 1 : (𝒫).carrier) = p := moveP_one ρ p

private theorem act_smooth :
    ContMDiff (M':=(𝒫).carrier) (ModelWithCorners.prod IP IH) IP ∞
      (fun z : (𝒫).carrier × H.carrier => (moveP ρ z.1 z.2 : (𝒫).carrier)) := by
  rintro ⟨p,g⟩
  let s := pproj p
  let F := fun z : (𝒫).carrier × H.carrier => (pproj z.1,(χ s z.1).2 * z.2)
  have hf : ContMDiffAt (ModelWithCorners.prod IP IH) IB ∞ F (p,g) :=
    ((proj_smooth S H ρ π inv hp A).contMDiffAt.comp (p,g) contMDiffAt_fst).prodMk
      (((((chart_smooth_center S H ρ π inv hp A p).of_le (by simp)).comp
        (p,g) contMDiffAt_fst).snd).mul contMDiffAt_snd)
  have hh := chart_symm_smooth_center S H ρ π inv hp A (moveP ρ p g)
  rw [proj_move S H ρ π inv hp A, chart_move S H ρ π inv hp A _ _ (A.mem _)] at hh
  apply (((hh.of_le (by simp)).comp (p,g) hf)).congr_of_eventuallyEq
  have hm : ∀ᶠ z : (𝒫).carrier × H.carrier in 𝓝 (p,g), pproj z.1 ∈ A.domain s :=
    ((proj_smooth S H ρ π inv hp A).continuous.comp continuous_fst).continuousAt
      ((A.domain s).isOpen.mem_nhds (A.mem s))
  filter_upwards [hm] with z hz
  change moveP ρ z.1 z.2 = (χ s).symm (pproj z.1, (χ s z.1).2 * z.2)
  rw [← chart_move S H ρ π inv hp A s z.1 hz]
  apply Eq.symm
  apply (χ s).left_inv
  apply (src S H ρ π inv hp A _ _).mpr
  rw [proj_move S H ρ π inv hp A]
  exact hz

private theorem act_torsor (p q : (𝒫).carrier) (h : pproj p = pproj q) :
    ∃! g : H.carrier, moveP ρ p g = q := by
  let s := pproj p
  have hm : pproj p ∈ A.domain s := A.mem _
  have hn : pproj q ∈ A.domain s := h ▸ hm
  have move (g : H.carrier) := chart_move S H ρ π inv hp A s p hm g
  have target : χ s q = (pproj p,(χ s q).2) := by
    rw [h]
    simpa only [act_unit S H ρ π inv hp A,mul_one] using chart_move S H ρ π inv hp A s q hn 1
  refine ⟨(χ s p).2⁻¹ * (χ s q).2, ?_, ?_⟩
  · apply (χ s).injOn _ ((src S H ρ π inv hp A _ _).mpr hn)
    · rw [move, mul_inv_cancel_left]
      exact target.symm
    · apply (src S H ρ π inv hp A _ _).mpr
      rw [proj_move S H ρ π inv hp A]
      exact hm
  · intro g hg
    have he := move g
    rw [hg] at he
    have hv : (χ s q).2 = (χ s p).2 * g := congrArg Prod.snd he
    rw [hv, inv_mul_cancel_left]

/-- The principal atlas has the suspension projection and the right action on representatives. -/
def flatPrincipalAtlas :
    PrincipalAtlas ℂ S.model H.model (𝒫).model S.carrier H.carrier (𝒫).carrier where
  proj := pproj
  act := fun z => moveP ρ z.1 z.2
  regularProj := proj_smooth S H ρ π inv hp A
  regularAct := act_smooth S H ρ π inv hp A
  rightOne := moveP_one ρ
  rightMul := moveP_mul ρ
  over := pProj_move ρ π inv
  torsor := act_torsor S H ρ π inv hp A
  frames := by
    intro s
    let σ := fun t => (χ s).symm (t,1)
    let τ := fun p => (χ s p).2
    have eq (t : S.carrier) (ht : t ∈ A.domain s) : pproj (σ t) = t := by
      unfold σ
      rw [write_rep S H ρ π inv hp A _ _ ht]
      exact A.unitPoint_base s t ht
    refine ⟨A.domain s,σ,τ,(A.domain s).isOpen,A.mem s,?_,?_⟩
    · intro t ht
      have hw := (χ s).right_inv (tgt S H ρ π inv hp A s t ht 1)
      refine ⟨eq t ht,?_,?_⟩
      · let p := σ t
        have hm := chart_symm_smooth_center S H ρ π inv hp A p
        have he : pproj p = t := eq t ht
        rw [he] at hm
        let F := (χ s).symm.trans (χ t)
        let : MulAction Γ H.carrier := MulAction.compHom H.carrier ρ
        let : ContinuousConstSMul Γ H.carrier := ⟨fun _ => continuous_const.mul continuous_id⟩
        have sm : ContMDiffOn IB IB ⊤ F F.source :=
          contMDiffOn_changeChart (B:=S.model) (V:=H.model) (O:=A.domain t)
            (J:=A.domain s) π inv (A.chart t) (A.chart s) hp
            ⟨_,A.mem _⟩ ⟨_,A.mem _⟩ (fun g => (contMDiff_const (c:=ρ g)).mul contMDiff_id)
        have hf : (t,(1 : H.carrier)) ∈ F.source := ⟨tgt S H ρ π inv hp A _ _ ht _,
          (src S H ρ π inv hp A t p).mpr (he.symm ▸ A.mem t)⟩
        have hpair : ContMDiffAt IS IB ⊤ (fun z => (z,(1:H.carrier))) t :=
          contMDiffAt_id.prodMk contMDiffAt_const
        apply ((hm.comp t ((sm.contMDiffAt (F.open_source.mem_nhds hf)).comp t hpair)).of_le
          (by simp)).congr_of_eventuallyEq
        have hn : ∀ᶠ z in 𝓝 t, (z,(1:H.carrier)) ∈ F.source :=
          hpair.continuousAt (F.open_source.mem_nhds hf)
        filter_upwards [hn] with z hz
        exact ((χ t).left_inv hz.2).symm
      · intro g
        have hm : pproj (σ t) ∈ A.domain s := (eq t ht).symm ▸ ht
        have hv : χ s (σ t) = (t,1) := hw
        change (χ s (moveP ρ (σ t) g)).2 = g
        rw [chart_move S H ρ π inv hp A _ _ hm, hv]
        exact one_mul _
    · intro p h
      refine ⟨?_, ((chart_smooth S H ρ π inv hp A s p h).snd.of_le (by simp))⟩
      change moveP ρ ((χ s).symm (pproj p,1)) (χ s p).2 = p
      have hj : (pproj p,(χ s p).2) = χ s p := by
        simpa only [act_unit S H ρ π inv hp A,mul_one] using (chart_move S H ρ π inv hp A s p h 1).symm
      have hh : (χ s).symm (pproj p,(χ s p).2) = p := by
        rw [hj]
        exact (χ s).left_inv ((src S H ρ π inv hp A _ _).mpr h)
      rw [write_rep S H ρ π inv hp A _ _ h] at hh ⊢
      change pRep ρ (A.unitPoint s _ h) (1 * (χ s p).2) = p
      rw [one_mul]
      exact hh

theorem flatPrincipalAtlas_proj_act :
    (flatPrincipalAtlas S H ρ π inv hp A).proj = pProj ρ π inv ∧
    (flatPrincipalAtlas S H ρ π inv hp A).act = fun z => moveP ρ z.1 z.2 :=
  ⟨rfl,rfl⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
