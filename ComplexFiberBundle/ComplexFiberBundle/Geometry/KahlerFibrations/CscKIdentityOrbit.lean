import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedLieTransitions
import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedIdentityRealForm
import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedChernPullback
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Algebra.LieAlgebras
open ComplexFiberBundle.Algebra.LieGroups
open ComplexFiberBundle.Geometry.Mabuchi.Homogeneous
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima.PolarizedAction
open private smooth_pull_at_one from ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedActionRestriction

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ⊤ Y]
  [CompactSpace Y] [T2Space Y]
  {ι : Type*} {L : LineAtlas n Y ι} {om : Forms n Y}
  {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]

local notation "Z" => Coord n

omit [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ,Z) ⊤ Y] in
private theorem pull_action_one (A : PolarizedAction L (complexFrame G)) (form : Forms n Y) :
    pull (A.act 1) form = form := by
  rw [show A.act 1 = 1 from bihol_ext A.one,pull_one]

omit [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ,Z) ⊤ Y] in
private theorem pull_action_mul (A : PolarizedAction L (complexFrame G)) (form : Forms n Y)
    (g h : G.carrier) :
    pull (A.act (g*h)) form = pull (A.act h) (pull (A.act g) form) := by
  rw [show A.act (g*h) = A.act g * A.act h from bihol_ext (A.mul g h),pull_mul]

/-- Smooth linkage only involves cscK metrics in the class, with no
choice of automorphism, trivialization, or group action. -/
def CscKLinked (L : LineAtlas n Y ι) (u v : Forms n Y) : Prop :=
  ∃ (B S : Type) (_ : NormedAddCommGroup B) (_ : NormedSpace ℝ B)
    (_ : FiniteDimensional ℝ B) (_ : TopologicalSpace S) (_ : ChartedSpace B S)
    (_ : IsManifold 𝓘(ℝ,B) ∞ S) (a b : S) (η : S → Forms n Y),
    CscKFamily B L univ η ∧ b ∈ connectedComponent a ∧ η a = u ∧ η b = v

section Family
variable {B S : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [FiniteDimensional ℝ B] [TopologicalSpace S] [ChartedSpace B S]
  [IsManifold 𝓘(ℝ,B) ∞ S] {η : S → Forms n Y}

/-- Normalize the correcting maps at the centre. After shrinking, each
correction belongs to the identity component in the Lie group topology. -/
private theorem local_identity_change (A : PolarizedAction L (complexFrame G))
    (h : CscKFamily B L univ η) (s : S) :
    ∀ᶠ t in 𝓝 s, ∃ g ∈ connectedComponent (1 : G.carrier),
      pull (A.act g) (η t) = η s := by
  classical
  let : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  obtain ⟨V,a,ho,hs,_,da,ha⟩ := h.local_change isOpen_univ s (mem_univ _)
  let b := fun t => if ht : t ∈ V then (⟨a t,(ha t ht).1⟩ : polarizedGroup L) else 1
  let j := (polarizedModel A).symm ∘ b
  have ej (t) (ht : t ∈ V) : A.act (j t) = a t := by
    apply bihol_ext
    intro y
    rw [show j t = (polarizedModel A).symm (b t) from rfl,polarizedModel_eval]
    unfold b
    rw [dite_eq_left ht]
    rfl
  have dj : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,G.model) ∞ j s := by
    apply actionFamilySmooth A
    filter_upwards [ho.mem_nhds hs] with t ht y
    have hp : ContMDiffAt 𝓘(ℝ,B) ((𝓘(ℝ,B)).prod 𝓘(ℝ,Z)) ∞
        (fun u => (u,y)) t := contMDiffAt_id.prodMk contMDiffAt_const
    apply ((da t ht y).1.comp t hp).congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds ht] with z hz
    rw [ej z hz]
    rfl
  have lim : Tendsto (fun t => j t * (j s)⁻¹) (𝓝 s) (𝓝 1) := by
    simpa only [mul_inv_cancel] using dj.continuousAt.tendsto.mul_const (j s)⁻¹
  have hs' : pull (A.act (j s)) (η s) = η s := by rw [ej s hs];exact (ha s hs).2
  filter_upwards [ho.mem_nhds hs,lim.eventually ((identitySubgroup_open G).mem_nhds
    (identitySubgroup G).one_mem)] with t ht hg
  refine ⟨j t * (j s)⁻¹,hg,?_⟩
  rw [pull_action_mul,ej t ht,(ha t ht).2]
  exact (congrArg (pull (A.act (j s)⁻¹)) hs'.symm).trans (by
    rw [← pull_action_mul,mul_inv_cancel,pull_action_one])

theorem CscKFamily.identity_match (A : PolarizedAction L (complexFrame G))
    (h : CscKFamily B L univ η) {s t : S} (ht : t ∈ connectedComponent s) :
    ∃ g ∈ connectedComponent (1 : G.carrier), pull (A.act g) (η s) = η t := by
  let : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  let C := {u : S | ∃ g ∈ identitySubgroup G, pull (A.act g) (η u) = η t}
  have ho : IsOpen C := by
    apply isOpen_iff_mem_nhds.mpr
    rintro u ⟨g,hg,eg⟩
    filter_upwards [local_identity_change A h u] with v hv
    obtain ⟨k,hk,ek⟩ := hv
    exact ⟨k*g,(identitySubgroup G).mul_mem hk hg,by rw [pull_action_mul,ek,eg]⟩
  have hc : IsClosed C := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro u hu
    filter_upwards [local_identity_change A h u] with v hv
    obtain ⟨k,hk,ek⟩ := hv
    rintro ⟨g,hg,eg⟩
    refine hu ⟨k⁻¹*g,(identitySubgroup G).mul_mem ((identitySubgroup G).inv_mem hk) hg,?_⟩
    rw [pull_action_mul,← ek,← pull_action_mul A (η v) k k⁻¹,mul_inv_cancel,pull_action_one,eg]
  have hm : t ∈ C := ⟨1,(identitySubgroup G).one_mem,pull_action_one A _⟩
  have hs : s ∈ connectedComponent t := by
    rw [← connectedComponent_eq ht]
    exact mem_connectedComponent
  exact (show IsClopen C from ⟨hc,ho⟩).connectedComponent_subset hm hs

end Family

omit [CompactSpace Y] [T2Space Y] in
theorem orbitCscKFamily
    (A : PolarizedAction L (complexFrame G)) (ho : Kahler om) (hL : InChernClass L om)
    (hc : ∃ s : ℝ, ∀ c : Patch n Y, ∀ x ∈ c.dom, CscK.scalar (om c) x = s) :
    CscKFamily G.model L univ (fun g : G.carrier => pull (A.act g) om) := by
  let : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  obtain ⟨r,hr⟩ := hc
  refine ⟨?_,fun g _ => inChernClass_pull hL (A.lift g),
    fun g _ => ⟨r,fun c x hx => hr (move (A.act g) c) x hx⟩,?_⟩
  · intro g _
    refine ⟨fun c => ho.1 (move (A.act g) c),?_⟩
    intro c d z f hz hf hd he a b
    exact ho.2 (move (A.act g) c) (move (A.act g) d) z f hz hf hd
      (he.mono fun _ h => congrArg (fun y => (A.act g).e y) h) a b
  intro m _ c p hp
  let u := chartAt G.model m
  let g := u.symm p.1
  let v := fun t => u.symm t * g⁻¹
  let C := complexFrame G
  let d := move (A.act g) c
  have hv : v p.1 = 1 := mul_inv_cancel _
  have du : ContMDiffAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) ∞ u.symm p.1 :=
    (contMDiffOn_chart_symm (I := 𝓘(ℂ,G.model))).contMDiffAt (u.open_target.mem_nhds hp.1.1)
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
      pull (A.act (C.pt x.1)) om d x.2) (q p) := by
    simp only [q,hv,C.read_one]
    exact smooth_pull_at_one A ho d _ hp.2
  have ht : Tendsto (fun x : G.model × Z => v x.1) (𝓝 p) (𝓝 1) := by
    rw [← hv]
    exact dv.continuousAt.tendsto.comp continuousAt_fst
  apply ContDiffAt.contDiffWithinAt
  apply (dg.comp p dq).congr_of_eventuallyEq
  filter_upwards [ht.eventually C.pt_read] with x hx
  change pull (A.act (u.symm x.1)) om c x.2 =
    pull (A.act (C.pt (C.read (v x.1)))) om d x.2
  rw [show C.pt (C.read (v x.1)) = v x.1 from hx]
  have he : move (A.act (u.symm x.1)) c = move (A.act (v x.1)) d := by
    refine Patch.ext rfl ?_
    funext y
    exact (congrArg (fun a => (A.act a).e (c.param y))
      (inv_mul_cancel_right (u.symm x.1) g).symm).trans (A.mul (v x.1) g _)
  exact congrArg (fun a => om a x.2) he

/-- The smooth connected family class of a cscK form equals exactly
its orbit under the identity component of the polarized group. -/
theorem cscKLinked_iff_identityOrbit
    (A : PolarizedAction L (complexFrame G)) (ho : Kahler om) (hL : InChernClass L om)
    (hc : ∃ s : ℝ, ∀ c : Patch n Y, ∀ x ∈ c.dom, CscK.scalar (om c) x = s)
    (v : Forms n Y) :
    CscKLinked L om v ↔
    ∃ g ∈ connectedComponent (1 : G.carrier), pull (A.act g) om = v := by
  constructor
  · rintro ⟨B,S,nB,rB,fB,tS,cS,iS,a,b,η,hη,hb,ha,he⟩
    rw [← ha,← he]
    exact hη.identity_match A hb
  · rintro ⟨g,hg,rfl⟩
    let : FiniteDimensional ℝ G.model := FiniteDimensional.trans ℝ ℂ _
    let : IsManifold 𝓘(ℝ,G.model) ∞ G.carrier := Submersion.underlyingRealManifold
    exact ⟨G.model,G.carrier,inferInstance,inferInstance,inferInstance,inferInstance,
      inferInstance,inferInstance,1,g,_,orbitCscKFamily A ho hL hc,hg,pull_action_one A _,rfl⟩

/-- To use the full component criterion it suffices to connect the
pullbacks to the reference form through smooth polarized cscK families.
Existence of such families for all pullbacks is a separate global issue. -/
theorem reductivity_of_cscKFamilies
    (A : PolarizedAction L (complexFrame G)) (ho : Kahler om) (hL : InChernClass L om)
    (hc : ∃ s : ℝ, ∀ c : Patch n Y, ∀ x ∈ c.dom, CscK.scalar (om c) x = s)
    (h : ∀ g : G.carrier, CscKLinked L om (pull (A.act g) om)) :
    IsReductiveComplexGroup G ∧ IsMaximalCompact (polarizedStabilizer A om) := by
  apply (polarizedGroupReductivity A ho hL hc).2.2
  apply (meets_components_iff_orbit A om).mpr
  refine Subset.antisymm ?_ (image_subset_range _ _)
  rintro _ ⟨g,rfl⟩
  exact (cscKLinked_iff_identityOrbit A ho hL hc _).mp (h g)

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
