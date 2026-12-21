import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatLocalizedData


noncomputable section
open Filter Set
open scoped Topology ContDiff Manifold
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

open CompactRealFormMetricDescent Hadamard Hadamard.GeodesicallyComplete Parabolic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open Metric
variable {S D Y : Type*} [TopologicalSpace S] [TopologicalSpace D] [TopologicalSpace Y]
  {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace E S] [ChartedSpace E D]
  [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]
  {Γ : Type*} [Group Γ] [MulAction Γ D]
  {π : D → S} {f : D → Y} {m : Y → Bil F} {L : Γ → Y → Y}

namespace HeatCover

variable (P : HeatCover E F π f)

open Classical in
/-- Cut off the vector in frame j and transport it back to frame i. -/
def weight (L : Γ → Y → Y) (i j : Fin P.count) (x : E) : F →L[ℝ] F :=
  if x ∈ (P.patch i).overlapSet (P.patch j) then
    P.ψ j ((P.patch i).base.symm x) •
      (P.patch j).transport (P.patch i) L ((P.patch i).shift (P.patch j) x)
  else 0

/-- Local potentials, written in the frame of chart i and added. -/
def localSum (L : Γ → Y → Y) (w : Fin P.count → E × ℝ → F)
    (i : Fin P.count) (p : E × ℝ) : F :=
  ∑ j, P.weight L i j p.1 (w j ((P.patch i).shift (P.patch j) p.1,p.2))

omit [IsManifold 𝓘(ℝ,F) ∞ Y] in
lemma weight_of_mem {i j : Fin P.count} {x : E} (L : Γ → Y → Y)
    (h : x ∈ (P.patch i).overlapSet (P.patch j)) :
    P.weight L i j x = P.ψ j ((P.patch i).base.symm x) •
      (P.patch j).transport (P.patch i) L ((P.patch i).shift (P.patch j) x) := by
  rw [weight,ite_eq_left h]

omit [IsManifold 𝓘(ℝ,F) ∞ Y] in
lemma weight_zero {i j : Fin P.count} {x : E} (L : Γ → Y → Y)
    (h : x ∉ (P.patch i).overlapSet (P.patch j)) : P.weight L i j x = 0 := by
  rw [weight,ite_eq_right h]

omit [IsManifold 𝓘(ℝ,F) ∞ Y] in
lemma weight_zero_near {i j : Fin P.count} {x : E} (L : Γ → Y → Y)
    (hx : x ∈ ball (P.patch i).center (4*(P.patch i).r))
    (h : x ∉ (P.patch i).overlapSet (P.patch j)) :
    P.weight L i j =ᶠ[𝓝 x] 0 := by
  let A := P.patch i
  let B := P.patch j
  have hu : A.base.symm x ∈ (tsupport (P.ψ j))ᶜ := by
    intro ht
    exact h ⟨hx,B.regionMono (by linarith [B.hr]) (P.outer j ht)⟩
  have ht := (A.projects x (ball_subset_closedBall hx)).1
  filter_upwards [(A.base.symm.continuousAt ht)
    ((isClosed_tsupport (P.ψ j)).isOpen_compl.mem_nhds hu)] with z hz
  have hn : P.ψ j (A.base.symm z) = 0 := by
    by_contra hne
    exact hz (subset_tsupport _ hne)
  by_cases hs : z ∈ (P.patch i).overlapSet (P.patch j)
  · rw [P.weight_of_mem L hs,show P.ψ j ((P.patch i).base.symm z) = 0 from hn,zero_smul]
    rfl
  · exact P.weight_zero L hs

variable (H : HeatDeck (E:=E) π f m L)

include H in
theorem weight_smooth [ContinuousConstSMul Γ D] [IsManifold 𝓘(ℝ,E) ∞ D]
    [IsManifold 𝓘(ℝ,E) ∞ S] {i : Fin P.count} (j : Fin P.count) {x : E}
    (hx : x ∈ ball (P.patch i).center (4*(P.patch i).r)) :
    ContDiffAt ℝ ∞ (P.weight L i j) x := by
  let A := P.patch i
  let B := P.patch j
  by_cases h : x ∈ A.overlapSet B
  · have ht := (A.projects x (ball_subset_closedBall hx)).1
    have hb : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ A.base.symm x :=
      contMDiffOn_chart_symm.contMDiffAt (A.base.open_target.mem_nhds ht)
    have hψ : ContDiffAt ℝ ∞ (fun z => P.ψ j (A.base.symm z)) x :=
      contMDiffAt_iff_contDiffAt.mp ((P.smoothψ j _).comp x hb)
    have hm := (HeatPatch.transport_smooth H B A (A.shift_mem B h)).comp x (A.shift_smooth B h)
    apply (hψ.smul hm).congr_of_eventuallyEq
    filter_upwards [(A.open_overlapSet B).mem_nhds h] with z hz
    exact P.weight_of_mem (i:=i) (j:=j) L hz
  · exact (contDiffAt_const (c := (0 : F →L[ℝ] F))).congr_of_eventuallyEq
      (P.weight_zero_near L hx h)


include H in
theorem localSum_smooth [ContinuousConstSMul Γ D] [IsManifold 𝓘(ℝ,E) ∞ D]
    [IsManifold 𝓘(ℝ,E) ∞ S] {w : Fin P.count → E × ℝ → F}
    {i : Fin P.count} {x : E} {t : ℝ}
    (hx : x ∈ ball (P.patch i).center (4*(P.patch i).r))
    (hw : ∀ j, ∀ a : E, ContDiffAt ℝ ∞ (w j) (a,t)) :
    ContDiffAt ℝ ∞ (P.localSum L w i) (x,t) := by
  let A := P.patch i
  unfold localSum
  refine ContDiffAt.sum ?_
  intro j _
  let B := P.patch j
  by_cases h : x ∈ A.overlapSet B
  · have hf : ContDiffAt ℝ ∞ (fun p : E × ℝ => (A.shift B p.1,p.2)) (x,t) :=
      ((A.shift_smooth B h).comp (x,t) (f:=Prod.fst) contDiffAt_fst).prodMk contDiffAt_snd
    exact ((P.weight_smooth H j hx).comp (x,t) contDiffAt_fst).clm_apply
      ((hw j _).comp (x,t) hf)
  · have hz := P.weight_zero_near (i:=i) (j:=j) L hx h
    apply (contDiffAt_const (c := (0:F))).congr_of_eventuallyEq
    filter_upwards [(continuousAt_fst (p:=(x,t))).eventually hz] with p hp
    change P.weight L i j p.1 = 0 at hp
    rw [hp]
    rfl

variable [FiniteDimensional ℝ F] [T2Space Y] [SimplyConnectedSpace Y]
variable (C : GeodesicallyComplete m) (hn : NPC m)

include H C hn in
lemma weight_change {i k : Fin P.count} (j : Fin P.count) {x : E}
    (hx : x ∈ (P.patch i).overlapSet (P.patch k)) (v : F) :
    (P.patch i).transport (P.patch k) L x (P.weight L i j x v) =
      P.weight L k j ((P.patch i).shift (P.patch k) x) v := by
  let A := P.patch i
  let B := P.patch j
  let R := P.patch k
  have hs : R.base.symm (A.shift R x) = A.base.symm x :=
    R.base.left_inv hx.2.1
  have ht : R.shift B (A.shift R x) = A.shift B x := congrArg B.base hs
  have hd := A.shift_mem R hx
  by_cases h : x ∈ A.overlapSet B
  · have hr : A.shift R x ∈ R.overlapSet B := R.overlap_mem B hx.2 h.2
    rw [P.weight_of_mem (i:=i) (j:=j) L h,P.weight_of_mem (i:=k) (j:=j) L hr,
      smul_apply,smul_apply,map_smul]
    change P.ψ j (A.base.symm x) • A.transport R L x (B.transport A L (A.shift B x) v) =
      P.ψ j (R.base.symm (A.shift R x)) • B.transport R L (R.shift B (A.shift R x)) v
    have hb : A.shift B x ∈ B.overlapSet R := B.overlap_mem R h.2 hx.2
    have e := HeatPatch.transport_comp H B A R C hn (A.shift_mem B h) hb v
    rw [A.shift_left B h] at e
    rw [ht,hs,e]
  · have hr : A.shift R x ∉ R.overlapSet B := by
      intro hu
      apply h
      refine ⟨hx.1,?_⟩
      change A.base.symm x ∈ B.region (4*B.r)
      rw [← hs]
      exact hu.2
    rw [P.weight_zero (i:=i) (j:=j) L h,P.weight_zero (i:=k) (j:=j) L hr]
    simp

include H C hn in
theorem localSum_coherent (w : Fin P.count → E × ℝ → F) (I : Set ℝ) :
    P.Coherent L (P.localSum L w) I := by
  intro i k x t _ A R hx _ _
  unfold localSum
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have ht : R.shift (P.patch j) (A.shift R x) = A.shift (P.patch j) x :=
    congrArg (P.patch j).base (R.base.left_inv hx.2.1)
  change P.weight L k j (A.shift R x) (w j (R.shift (P.patch j) (A.shift R x),t)) =
    A.transport R L x (P.weight L i j x (w j (A.shift (P.patch j) x,t)))
  rw [ht,P.weight_change H C hn (i:=i) (k:=k) j hx]

end HeatCover

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
