import ComplexFiberBundle.Geometry.HodgeVariation.CentralAutomorphismComparison
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContinuousMap unitInterval
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedOrbit
open MarkedSeparation
open MarkedGluing MarkedPoints MarkedPatch MarkedAtlas

set_option maxHeartbeats 2400000

universe u v

variable {S : Type v} [TopologicalSpace S]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {A : Opens V}
  {C : A → Curve.{u,v} S} {a : A}

open Presentation
variable {G : Type*}
  (P : Presentation C a)
  (d : G → A → A) (h : G → A → S ≃ₜ S)


variable [Group G] [CompactSpace S] [T2Space S] [FiniteDimensional ℂ V]
  {g : ℕ} (hg : HasGenus S g) (h2 : 2 ≤ g)
  (hi : P.InjectiveKS)

/-- Lifts assigned separately to central automorphisms have only
their central group relations prescribed. -/
structure CentralGroup (C : A → Curve.{u,v} S) (a : A)
    (d : G → A → A) (h : G → A → S ≃ₜ S) : Prop extends Extensions C a d h where
  cont_base : ∀ k, ∀ᶠ b in 𝓝 a, ContinuousAt (d k) b
  cont_fwd : ∀ k s, ContinuousAt (fun w : A × S => h k w.1 w.2) (a,s)
  fwd : ∀ k, ∀ᶠ b in 𝓝 a, HolomorphicMap ((C (d k b)).mark ∘ h k b ∘ (C b).mark.symm)
  one : h 1 a = Homeomorph.refl S
  mul : ∀ k l, h (k*l) a = (h l a).trans (h k a)
  inj : Function.Injective (fun k => h k a)

def Laws (d : G → A → A) (h : G → A → S ≃ₜ S) (b : A) :=
  d 1 b = b ∧ h 1 b = Homeomorph.refl S ∧
  ∀ k l, d (k*l) b = d k (d l b) ∧ h (k*l) b = (h l b).trans (h k (d l b))

include hg h2 hi in
theorem local_unit (e : CentralGroup C a d h) :
    ∀ᶠ b in 𝓝 a, d 1 b = b ∧ h 1 b = Homeomorph.refl S := by
  have ht : Tendsto id (𝓝 a) (𝓝 a) := tendsto_id
  have hu := determines P d h hg h2 hi e.toExtensions 1
    (fun _ => Homeomorph.refl S) ht ht
    (fun s => by rw [e.one]; exact tendsto_snd)
  filter_upwards [hu] with b hb
  apply hb
  have he : ((C b).mark ∘ Homeomorph.refl S ∘ (C b).mark.symm) = id := by
    ext x
    exact (C b).mark.apply_symm_apply x
  change HolomorphicMap ((C b).mark ∘ Homeomorph.refl S ∘ (C b).mark.symm)
  rw [he]
  intro x
  change AnalyticAt ℂ (chartAt ℂ x ∘ id ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)
  apply analyticAt_id.congr
  filter_upwards [(chartAt ℂ x).open_target.mem_nhds
    ((chartAt ℂ x).map_source (mem_chart_source ℂ x))] with y hy
  exact ((chartAt ℂ x).right_inv hy).symm

include hg h2 hi in
theorem local_product (e : CentralGroup C a d h) (k l : G) :
    ∀ᶠ b in 𝓝 a, d (k*l) b = d k (d l b) ∧ h (k*l) b = (h l b).trans (h k (d l b)) := by
  have hd (m : G) : Tendsto (d m) (𝓝 a) (𝓝 a) := by
    simpa only [e.fix] using (e.cont m).tendsto
  let F := fun b => (h l b).trans (h k (d l b))
  have ht (s : S) : Tendsto (fun w : A × S => F w.1 w.2)
      (𝓝 a ×ˢ 𝓝 s) (𝓝 (h (k*l) a s)) := by
    have h₁ := (e.cont_fwd l s).tendsto
    rw [nhds_prod_eq] at h₁
    rw [e.mul]
    exact (e.cont_fwd k _).tendsto.comp (((hd l).comp tendsto_fst).prodMk_nhds h₁)
  have hp := determines P d h hg h2 hi e.toExtensions (k*l) F tendsto_id
    ((hd k).comp (hd l)) ht
  filter_upwards [hp,e.fwd l,(hd l).eventually (e.fwd k)] with b hb hl hk
  apply hb
  have H := MarkedMaps.hol_trans
    (h := ((C b).mark.symm.trans (h l b)).trans (C (d l b)).mark)
    (k := ((C (d l b)).mark.symm.trans (h k (d l b))).trans (C (d k (d l b))).mark)
    hl hk
  change HolomorphicMap (fun s => (C (d k (d l b))).mark
    (h k (d l b) ((C (d l b)).mark.symm ((C (d l b)).mark
      (h l b ((C b).mark.symm s)))))) at H
  change HolomorphicMap ((C (d k (d l b))).mark ∘ F b ∘ (C b).mark.symm)
  simpa only [F,Function.comp_def,Homeomorph.trans_apply,Homeomorph.symm_apply_apply] using H

variable [ChartedSpace Plane S]

omit [NormedSpace ℂ V] [FiniteDimensional ℂ V] in
include hg h2 in
theorem finite_index (e : CentralGroup C a d h) : Finite G := by
  let A := (C a).mark
  let F := fun k => (A.symm.trans (h k a)).trans A
  apply Set.finite_univ_iff.mp
  apply Set.Finite.of_injOn (f := F) _ _ (IsomSpace.finite_biholomorphisms hg h2 (C a))
  · intro k _
    have hf := (e.fwd k).self_of_nhds
    have hb := (e.hol k).self_of_nhds
    rw [e.fix] at hf hb
    exact ⟨hf,hb⟩
  · intro k _ l _ hh
    apply e.inj
    apply Homeomorph.ext
    intro s
    apply A.injective
    have he : F k (A s) = F l (A s) := DFunLike.congr_fun hh (A s)
    simpa only [F,Homeomorph.trans_apply,Homeomorph.symm_apply_apply] using he

include hg h2 hi in
theorem laws_near (e : CentralGroup C a d h) :
    ∀ᶠ b in 𝓝 a, Laws d h b := by
  let _ := finite_index d h hg h2 e
  have hp : ∀ᶠ b in 𝓝 a, ∀ k l, d (k*l) b = d k (d l b) ∧
      h (k*l) b = (h l b).trans (h k (d l b)) :=
    eventually_all.mpr fun k => eventually_all.mpr fun l => local_product P d h hg h2 hi e k l
  exact ((local_unit P d h hg h2 hi e).and hp).mono
    fun _ hb => ⟨hb.1.1,hb.1.2,hb.2⟩

include hg h2 hi in
/-- A single invariant open neighborhood supports all composition
laws, continuous parameter maps, and both directions of holomorphy. -/
theorem shrink_action (e : CentralGroup C a d h) (hc : MovingCharts C) :
    ∃ U ∈ 𝓝 a, IsOpen U ∧
      (∀ b ∈ U, Laws d h b) ∧
      (∀ k b, b ∈ U → d k b ∈ U ∧ ContinuousAt (d k) b ∧
        HolomorphicMap ((C (d k b)).mark ∘ h k b ∘ (C b).mark.symm) ∧
        HolomorphicMap ((C b).mark ∘ (h k b).symm ∘ (C (d k b)).mark.symm)) ∧
      ∀ b ∈ U, ∀ c ∈ U, ∀ f : (C b).X ≃ₜ (C c).X,
        HolomorphicMap f → HolomorphicMap f.symm →
        ∃ k, d k b = c ∧ ∀ s, (C c).mark.symm (f ((C b).mark s)) = h k b s := by
  let _ := finite_index d h hg h2 e
  obtain ⟨W,hW,_,hor⟩ := shrink P d h hg h2 hc hi e.toExtensions
  let Q := fun b => ∀ k, ContinuousAt (d k) b ∧
    HolomorphicMap ((C (d k b)).mark ∘ h k b ∘ (C b).mark.symm) ∧
    HolomorphicMap ((C b).mark ∘ (h k b).symm ∘ (C (d k b)).mark.symm)
  let T := {b | b ∈ W ∧ Laws d h b ∧ Q b}
  have hq : ∀ᶠ b in 𝓝 a, Q b :=
    eventually_all.mpr fun k => (e.cont_base k).and ((e.fwd k).and (e.hol k))
  have ht : T ∈ 𝓝 a := inter_mem hW (inter_mem (laws_near P d h hg h2 hi e) hq)
  let U := {b | b ∈ interior T ∧ ∀ k, d k b ∈ interior T}
  have hu : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro b hb
    have hv := interior_subset hb.1
    exact inter_mem (isOpen_interior.mem_nhds hb.1)
      (show ∀ᶠ x in 𝓝 b, ∀ k, d k x ∈ interior T from
        eventually_all.mpr fun k => (hv.2.2 k).1 (isOpen_interior.mem_nhds (hb.2 k)))
  have ha : a ∈ U := by
    have ha' := mem_interior_iff_mem_nhds.mpr ht
    exact ⟨ha',fun k => by rw [e.fix]; exact ha'⟩
  refine ⟨U,hu.mem_nhds ha,hu,fun _ hb => (interior_subset hb.1).2.1,?_,
    fun b hb c hc' => hor b (interior_subset hb.1).1 c (interior_subset hc'.1).1⟩
  intro k b hb
  have hv := interior_subset hb.1
  refine ⟨⟨hb.2 k,fun l => ?_⟩,hv.2.2 k⟩
  rw [← (hv.2.1.2.2 l k).1]
  exact hb.2 (l*k)

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedOrbit
end
