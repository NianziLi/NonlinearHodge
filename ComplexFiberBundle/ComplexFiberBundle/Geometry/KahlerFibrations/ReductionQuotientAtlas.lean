import Batteries.Tactic.OpenPrivate
import ComplexFiberBundle.Geometry.ChernConnections.ReductionUnitaryCharts
import ComplexFiberBundle.Geometry.KahlerFibrations.PrincipalAxes

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ChernConnection
open NzLean.RelativelyKahlerFibrations.Lemma426
open NzLean.RelativelyKahlerFibrations.Definition411
open ComplexFiberBundle.Geometry.ChernConnections.Assoc423

open private same_representative fiber_coordinate real_map coord_formula
  from ComplexFiberBundle.Geometry.ChernConnections.ReductionUnitaryCharts

namespace ComplexFiberBundle.Geometry.KahlerFibrations.Coupling

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2400000

variable {S H P Y X : ComplexManifold.{0}}
  [Group H.carrier] [MulAction H.carrier Y.carrier]
  {K J D R : Type}
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [Group J] [TopologicalSpace J] [ChartedSpace K J]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace R] [ChartedSpace D R]
  {π : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier}

local notation "IS" => 𝓘(ℝ,S.model)
local notation "IY" => 𝓘(ℝ,Y.model)
local notation "IX" => 𝓘(ℝ,X.model)
local notation "FJ" => 𝓘(ℝ,K)
local notation "IR" => 𝓘(ℝ,D)
local notation "IZ" => (ModelWithCorners.prod IR IY)

local notation "IH" => 𝓘(ℝ,H.model)
local notation "IP" => 𝓘(ℝ,P.model)

/-- The quotient on the reduction, without a universal complexification hypothesis. -/
def reductionMap (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (i : Reduction.WeakReduction π J K D R) (z : R × Y.carrier) :=
  Q.q (i.inc z.1,z.2)

/-- Right diagonal action on the product of the reduction and the fiber. -/
def diagonal (i : Reduction.WeakReduction π J K D R) (z : (R × Y.carrier) × J) :=
  (i.bundle.act (z.1.1,z.2), i.hom (z.2⁻¹) • z.1.2)

private theorem diagonal_smooth [LieGroup FJ ∞ J]
    (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (i : Reduction.WeakReduction π J K D R) :
    ContMDiff (ModelWithCorners.prod IZ FJ) IZ ∞ (diagonal (Y := Y) i) := by
  have h₁ : ContMDiff IZ IR ∞ (Prod.fst : R × Y.carrier → R) := contMDiff_fst
  have h₂ : ContMDiff IZ IY ∞ (Prod.snd : R × Y.carrier → Y.carrier) := contMDiff_snd
  have h₃ : ContMDiff (ModelWithCorners.prod IZ FJ) IZ ∞
      (Prod.fst : (R × Y.carrier) × J → R × Y.carrier) := contMDiff_fst
  have h₄ : ContMDiff (ModelWithCorners.prod IZ FJ) FJ ∞
      (Prod.snd : (R × Y.carrier) × J → J) := contMDiff_snd
  have hinv : ContMDiff FJ FJ ∞ (fun k : J => k⁻¹) := contMDiff_inv _ _
  exact (i.bundle.regularAct.comp ((h₁.comp h₃).prodMk h₄)).prodMk
    ((group_action_smooth Q).comp
      ((i.homSmooth.comp (hinv.comp h₄)).prodMk (h₂.comp h₃)))

private theorem diagonal_over (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (i : Reduction.WeakReduction π J K D R) (z : R × Y.carrier) (k : J) :
    reductionMap Q i (diagonal i (z,k)) = reductionMap Q i z := by
  symm
  exact (Q.orbits _ _ _ _).mpr ⟨i.hom k,i.intertwines z.1 k,
    by change z.2 = i.hom k • i.hom (k⁻¹) • z.2; rw [map_inv,smul_inv_smul]⟩

private theorem diagonal_torsor (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (i : Reduction.WeakReduction π J K D R) (z w : R × Y.carrier)
    (h : reductionMap Q i z = reductionMap Q i w) : ∃! k : J, diagonal i (z,k) = w := by
  have hb : i.bundle.proj z.1 = i.bundle.proj w.1 := by
    have hh := congrArg Q.f h
    simp only [reductionMap,Q.over,i.over] at hh
    exact hh
  obtain ⟨k,hk,hu⟩ := i.bundle.torsor _ _ hb
  refine ⟨k,Prod.ext hk ?_,fun u he => hu u (congrArg Prod.fst he)⟩
  have he := (diagonal_over Q i z k).trans h
  change Q.q (i.inc (i.bundle.act (z.1,k)),i.hom (k⁻¹) • z.2) = Q.q (i.inc w.1,w.2) at he
  rw [hk] at he
  exact same_representative Q he

variable [LieGroup 𝓘(ℂ,H.model) ∞ H.carrier]

/-- With a smooth choice of principal point a(w), express the unique
fiber coordinate at w in a local principal trivialization. -/
private theorem fiber_section (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    {O : Set X.carrier} (ho : IsOpen O) (a : X.carrier → P.carrier)
    (ha : ∀ w ∈ O, π.proj (a w) = Q.f w ∧ ContMDiffAt IX IP ∞ a w) :
    ∃ z : X.carrier → Y.carrier,
      ∀ w ∈ O, Q.q (a w,z w) = w ∧ ContMDiffAt IX IY ∞ z w := by
  classical
  have hw : ∀ w, ∃ z : Y.carrier, w ∈ O → Q.q (a w,z) = w := by
    intro w
    by_cases hw : w ∈ O
    · obtain ⟨z,hz⟩ := fiber_coordinate Q (ha w hw).1
      exact ⟨z,fun _ => hz⟩
    · obtain ⟨_,y,_⟩ := Q.sections w
      exact ⟨y w,fun h => (hw h).elim⟩
  choose z hz using hw
  refine ⟨z,fun w hw => ⟨hz w hw,?_⟩⟩
  obtain ⟨p,y,hp,hy,hq⟩ := Q.sections w
  obtain ⟨U,r,τ,hu,hxu,_,ht⟩ := π.frames (Q.f w)
  have hb (t) (h : Q.q (p t,y t) = t) : π.proj (p t) = Q.f t :=
    (Q.over _ _).symm.trans (congrArg Q.f h)
  have h₁ : ContMDiffAt IP IH ∞ τ (a w) :=
    real_map (ht _ ((ha w hw).1.symm ▸ hxu)).2
  have h₂ : ContMDiffAt IP IH ∞ τ (p w) :=
    real_map (ht _ ((hb w hq.self_of_nhds).symm ▸ hxu)).2
  have hinv : ContMDiff 𝓘(ℂ,H.model) 𝓘(ℂ,H.model) ∞
      (fun g : H.carrier => g⁻¹) := contMDiff_inv _ _
  have h₃ : ContMDiffAt IX IH ∞ (fun t => (τ (a t))⁻¹) w :=
    (real_map (hinv _)).comp w (h₁.comp w (ha w hw).2)
  have h₄ : ContMDiffAt IX IY ∞ (fun t => τ (p t) • y t) w :=
    (group_action_smooth Q _).comp w ((h₂.comp w hp).prodMk hy)
  have hd : ContMDiffAt IX IY ∞ (fun t => (τ (a t))⁻¹ • (τ (p t) • y t)) w :=
    (group_action_smooth Q _).comp w (h₃.prodMk h₄)
  apply hd.congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds hw,(smooth_projection Q w).continuousAt
    (hu.mem_nhds hxu),hq] with t htO htU hqt
  have hh := (ht (a t) ((ha t htO).1.symm ▸ htU)).1
  have hh' := (ht (p t) ((hb t hqt).symm ▸ htU)).1
  rw [(ha t htO).1] at hh
  rw [hb t hqt] at hh'
  exact coord_formula (σ := r) (τ := τ) Q hh hh' ((hz t htO).trans hqt.symm)

/-- In a local reduction frame σ the section over the associated bundle is
x ↦ (σ(f x), y(x)). The group coordinate only depends on the reduction point. -/
private theorem quotient_frames (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (i : Reduction.WeakReduction π J K D R) (x : X.carrier) :
    ∃ (O : Set X.carrier) (s : X.carrier → R × Y.carrier) (t : R × Y.carrier → J),
      IsOpen O ∧ x ∈ O ∧
      (∀ w ∈ O, reductionMap Q i (s w) = w ∧ ContMDiffAt IX IZ ∞ s w ∧
        ∀ k : J, t (diagonal i (s w,k)) = k) ∧
      ∀ z : R × Y.carrier, reductionMap Q i z ∈ O →
        diagonal i (s (reductionMap Q i z), t z) = z ∧ ContMDiffAt IZ FJ ∞ t z := by
  obtain ⟨U,σ,τ,ho,hx,hs,ht⟩ := i.bundle.frames (Q.f x)
  have ho' : IsOpen (Q.f ⁻¹' U) := ho.preimage (smooth_projection Q).continuous
  obtain ⟨y,hy⟩ := fiber_section Q ho' (fun w => i.inc (σ (Q.f w))) (by
    intro w hw
    exact ⟨(i.over _).trans (hs _ hw).1, (i.smooth _).comp w
      ((hs _ hw).2.1.comp w (smooth_projection Q w))⟩)
  let s := fun w => (σ (Q.f w),y w)
  refine ⟨Q.f ⁻¹' U,s,fun z => τ z.1,ho',hx,?_,?_⟩
  · intro w hw
    exact ⟨(hy w hw).1, ((hs _ hw).2.1.comp w (smooth_projection Q w)).prodMk
      (hy w hw).2,(hs _ hw).2.2⟩
  · intro z hz
    have hf : Q.f (reductionMap Q i z) = i.bundle.proj z.1 := (Q.over _ _).trans (i.over _)
    have hu : Q.f (reductionMap Q i z) ∈ U := hz
    have hz' := ht z.1 (hf ▸ hu)
    refine ⟨?_,hz'.2.comp z contMDiffAt_fst⟩
    obtain ⟨k,hk,_⟩ := diagonal_torsor Q i (s (reductionMap Q i z)) z (hy _ hu).1
    have he : τ z.1 = k := by
      rw [← congrArg Prod.fst hk]
      exact (hs _ hu).2.2 k
    change diagonal i (s (reductionMap Q i z),τ z.1) = z
    rw [he]
    exact hk

/-- The actual reduced quotient map carries a smooth real principal atlas
with structure group J and the inverse action on the fiber. -/
theorem reduced_quotient_atlas [LieGroup FJ ∞ J]
    (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (i : Reduction.WeakReduction π J K D R) :
    letI : ChartedSpace (D × Y.model) (R × Y.carrier) := prodChartedSpace D R Y.model Y.carrier
    ∃ q : PrincipalAtlas ℝ X.model K (D × Y.model) X.carrier J (R × Y.carrier),
      q.proj = reductionMap Q i ∧ ∀ (z : R × Y.carrier) (k : J),
        q.act (z,k) = (i.bundle.act (z.1,k), i.hom (k⁻¹) • z.2) := by
  let : ChartedSpace (D × Y.model) (R × Y.carrier) := prodChartedSpace D R Y.model Y.carrier
  refine ⟨⟨reductionMap Q i,diagonal i,?_,?_,?_,?_,?_,diagonal_torsor Q i,?_⟩,
    rfl,fun _ _ => rfl⟩
  · rw [modelWithCornersSelf_prod]
    have h₁ : ContMDiff IZ IR ∞ (Prod.fst : R × Y.carrier → R) := contMDiff_fst
    have h₂ : ContMDiff IZ IY ∞ (Prod.snd : R × Y.carrier → Y.carrier) := contMDiff_snd
    exact Q.smoothQ.comp ((i.smooth.comp h₁).prodMk h₂)
  · rw [modelWithCornersSelf_prod]
    exact diagonal_smooth Q i
  · intro z
    simp only [diagonal,i.bundle.rightOne,inv_one,map_one,one_smul,Prod.mk.eta]
  · intro z k l
    simp only [diagonal,i.bundle.rightMul,mul_inv_rev,map_mul,mul_smul]
  · exact diagonal_over Q i
  · rw [modelWithCornersSelf_prod]
    exact quotient_frames Q i

end ComplexFiberBundle.Geometry.KahlerFibrations.Coupling
end
