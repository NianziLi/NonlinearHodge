import NonlinearBKNMorphism.Geometry.HarmonicMetric.FiberClass
import NonlinearBKNMorphism.Geometry.Subfibrations.RestrictedMetric

/-!
# Openness of vertical positivity over the base

The positivity test in an adapted chart uses a fixed compact sphere.
Local triviality with compact fiber then gives a neighborhood of the
entire fiber, including when its tangent bundle has rank zero.
-/

noncomputable section
open Filter TopologicalSpace Set
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections
open NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved

namespace NonlinearBKNMorphism.HarmonicMetric

set_option maxHeartbeats 1000000

variable {B E X S Y : Type}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}
  {D : QuotientDbar P}

local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)

open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Definition42
open Graphs Graphs.ComplexCoordinates Bochner

namespace VerticalDet

variable (C : BaseCover (dolbeaultJ P D)) (hC : C.toCover.Smooth)
  (hD : RealizesDbar P D)

local notation "IM" => 𝓘(ℂ,B × E)
local notation "IR" => 𝓘(ℝ,B × E)

open Subfibrations Coupling.Global
open Graphs.Hamiltonian MetricChart
local notation "A" => B × E
local instance opFamilyDim : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

open Polarized.Potential Slices


namespace FiberClass
local notation "δ" => Coupling.Global.D

open private reverse from NonlinearBKNMorphism.Geometry.Correspondence.SymplecticPreservation

def Test (B E : Type) [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (α : Coupling.TwoForm (B × E)) : Prop :=
  ∀ v : E, v ≠ 0 → 0 < α ![(0,v),(0,Complex.I • v)]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ B] in
theorem test_open : IsOpen {α | Test B E α} := by
  let r := fun v : E => ![((0:B),v),((0:B),Complex.I • v)]
  have hr : Continuous r := by
    apply continuous_pi
    intro t
    fin_cases t
    · exact continuous_const.prodMk continuous_id
    · exact continuous_const.prodMk (continuous_const.smul continuous_id)
  let β := fun z : Coupling.TwoForm (B × E) × E => z.1 (r z.2)
  have hb : Continuous β := continuous_fst.eval (hr.comp continuous_snd)
  apply isOpen_iff_mem_nhds.mpr
  intro α hα
  have hs : ({α} : Set (Coupling.TwoForm (B × E))) ×ˢ Metric.sphere (0:E) 1 ⊆
      β ⁻¹' Ioi 0 := by
    rintro ⟨a,v⟩ ⟨ha,hv⟩
    change a = α at ha
    subst a
    exact hα v (by intro he; change v ∈ Metric.sphere (0:E) 1 at hv; simp [he] at hv)
  obtain ⟨U,V,ho,_,hu,hv,h⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere (0:E) 1) (isOpen_Ioi.preimage hb) hs
  refine mem_of_superset (ho.mem_nhds (hu (mem_singleton α))) ?_
  intro a ha v hne
  let t := ‖v‖⁻¹
  have ht : 0 < t := inv_pos.mpr (norm_pos_iff.mpr hne)
  have ht' : t • v ∈ Metric.sphere (0:E) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg ht.le]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)
  have hp : 0 < a (r (t • v)) := h (a := (a,t • v)) ⟨ha,hv ht'⟩
  have he : r (t • v) = ![t • ((0:B),v),t • ((0:B),Complex.I • v)] := by
    funext q
    fin_cases q <;> simp [r,Prod.smul_mk,smul_comm t Complex.I]
  rw [he] at hp
  change 0 < bilinear a (t • ((0:B),v)) (t • ((0:B),Complex.I • v)) at hp
  rw [map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul] at hp
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hp ht.le) ht.le

variable (α : TwoForm (B × E) X)

include hC hD in
theorem test_iff (i x : X) (hx : x ∈ (C.atPoint i).e.source) :
    Test B E (plot α (C.atPoint i).e.symm ((C.atPoint i).e x)) ↔ Positive P α x := by
  let c := (C.atPoint i).e
  let t := (C.product hC i).frame hx
  have h₁ := (hC i).contMDiffAt (c.open_source.mem_nhds hx)
  have h₂ := ((C.atPoint i).smooth_symm (hC i)).contMDiffAt
    (c.open_target.mem_nhds (c.map_source hx))
  have rev := reverse hx (h₁.mdifferentiableAt (by simp)) (h₂.mdifferentiableAt (by simp))
  have e (v : A) (a : E) (h : δ A A c x v = (0,a)) :
      plot α c.symm (c x) ![(0,a),(0,Complex.I • a)] = val α x ![v,Complex.I • v] := by
    have h' : δ A A c x (Complex.I • v) = (0,Complex.I • a) := by
      have hh := (C.atPoint i).cr x hx v
      change δ A A c x (inducedJ P D x v) = Complex.I • δ A A c x v at hh
      rw [hD,h] at hh
      exact hh.trans (by simp)
    rw [plot_eval,c.left_inv hx,← h',← h,rev,rev]
  constructor
  · intro h v hv hv'
    let a := graph10 P x (⟨v,hv⟩ : verticalSpace B E P.f x)
    have hd : δ A A c x v = (0,t a) := by
      have hh := total_vertical C hC i hx a
      unfold a at hh
      rw [realRepresentative_graph10] at hh
      exact hh
    rw [← e v (t a) hd]
    apply h
    intro he
    apply hv'
    exact (rev v).symm.trans (by rw [hd,he]; exact map_zero _)
  · intro h a ha
    let v := realRepresentative x (t.symm a)
    have hd : δ A A c x v.val = (0,a) :=
      (total_vertical C hC i hx (t.symm a)).trans (congrArg (Prod.mk 0) (t.apply_symm_apply a))
    change 0 < plot α c.symm (c x) ![(0,a),(0,Complex.I • a)]
    rw [e _ _ hd]
    apply h v.val v.property
    intro hv
    rw [hv,map_zero] at hd
    exact ha (congrArg Prod.snd hd.symm)

include hC hD in
theorem positive_open (hα : SmoothTwo α) : IsOpen {x | Positive P α x} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  let c := (C.atPoint x).e
  have ht : x ∈ c.source := C.mem x
  have h := (regularity_plot hα c.open_target ((C.atPoint x).smooth_symm (hC x))).1
  have h' : ContinuousAt (plot α c.symm ∘ c) x :=
    (h.continuousOn.continuousAt (c.open_target.mem_nhds (c.map_source ht))).comp
      (c.continuousAt ht)
  have hp : Test B E ((plot α c.symm ∘ c) x) := (test_iff C hC hD α x x ht).mpr hx
  filter_upwards [c.open_source.eventually_mem ht,
    h'.eventually (test_open.eventually_mem hp)] with y hy hp'
  exact (test_iff C hC hD α x y hy).mp hp'

include hC hD in
theorem fiber_open [CompactSpace Y] (hα : SmoothTwo α) : IsOpen {s | OnFiber P α s} := by
  apply isOpen_iff_mem_nhds.mpr
  intro s hs
  obtain ⟨U,e,hu,tr⟩ := P.locallyTrivial s
  have hk : IsOpen (e.target ∩ e.symm ⁻¹' {x | Positive P α x}) :=
    e.symm.isOpen_inter_preimage (positive_open C hC hD α hα)
  have ht : ({s} : Set S) ×ˢ (univ : Set Y) ⊆ e.target ∩ e.symm ⁻¹' {x | Positive P α x} := by
    rintro ⟨a,v⟩ ⟨ha,_⟩
    change a = s at ha
    subst a
    have he : (s,v) ∈ e.target := by rw [tr.target_eq]; exact ⟨hu,trivial⟩
    exact ⟨he,hs _ ((tr.over_base _ (e.map_target he)).symm.trans
      (congrArg Prod.fst (e.right_inv he)))⟩
  obtain ⟨V,W,ho,_,hv,hw,h⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ hk ht
  filter_upwards [ho.eventually_mem (hv (mem_singleton s)),tr.open_base.eventually_mem hu] with t ht hu'
  intro x hx
  have he : x ∈ e.source := by rw [tr.source_eq,mem_preimage,hx]; exact hu'
  have hp : Positive P α (e.symm (e x)) :=
    (h (a := e x) ⟨by rw [tr.over_base _ he,hx]; exact ht,hw (mem_univ _)⟩).2
  rwa [e.left_inv he] at hp

end FiberClass
end VerticalDet
end NonlinearBKNMorphism.HarmonicMetric
