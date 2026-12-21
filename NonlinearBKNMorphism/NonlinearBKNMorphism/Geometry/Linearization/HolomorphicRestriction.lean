import NonlinearBKNMorphism.Geometry.Linearization.SectionPseudo
import NonlinearBKNMorphism.Geometry.Linearization.HiggsFromCover
import NonlinearBKNMorphism.Geometry.Correspondence.IntegrableAtlas

/-!
# Testing the mixed pseudo-curvature by local holomorphic sections

An integrable quotient splitting gives a base-preserving complex atlas.
Each constant fiber slice defines a genuine local section through the
prescribed point. Restricting to these sections already detects the
mixed curvature. In the forward direction we use arbitrary holomorphic
sections and obtain holomorphicity of the operator-valued coefficient.
-/

noncomputable section

open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections

namespace NonlinearBKNMorphism.Graphs.BaseCover
open ComplexCoordinates Linearization Linearization.Curved NonlinearHodge.PaperGeometry

set_option maxHeartbeats 900000

universe u v w z
variable {B V W : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {u : SmoothSection B V P.f} {θ : AlmostHiggsField P}
  {D : QuotientDbar P} {x : X} {s : S}

local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)

local notation "IT" => 𝓘(ℂ,B × V)
local instance restrictionFinite : FiniteDimensional ℂ V :=
  Module.Finite.of_restrictScalars_finite ℝ ℂ V

variable (C : BaseCover (dolbeaultJ P D)) (hC : C.toCover.Smooth)

/-- The section equation on an open set and holomorphicity in the
complex atlas constructed from the given Dolbeault operator. -/
def LocalSection (U : Set S) (σ : S → X) : Prop :=
  (∀ s ∈ U, P.f (σ s) = s) ∧
  (letI := C.toCover.charts
   MDifferentiableOn IC IT σ U)

/-- Holomorphicity of the actual contraction in all product frames,
as a linear-map-valued coefficient. -/
def RestrictionHolomorphic (θ : AlmostHiggsField P) (U : Set S) (σ : S → X) : Prop :=
  ∀ (i : X) (s : S), s ∈ U → σ s ∈ (C.atPoint i).e.source →
    let c := C.product hC i
    DifferentiableAt ℂ (fun t => C.higgsCoeff hC i θ (c.c (σ (c.d.symm t)))) (c.d s)

/-- Vanishing tested on every chart and point of the total space. -/
def MixedZero (θ : AlmostHiggsField P) : Prop :=
  ∀ (i : X) (p : B × V), p ∈ (C.atPoint i).e.target → ∀ a b : B,
    let c := C.product hC i
    mixedPseudo (dbarCoefficient P D c.d.symm c.g c.c.symm b) (c.higgsLocal θ a) p b = 0

variable (i : X) {p : B × V} {U : Set S} {σ : S → X}

theorem mixed_read (θ : AlmostHiggsField P) (hp : p ∈ (C.atPoint i).e.target) (a b : B) :
    let c := C.product hC i
    mixedPseudo (dbarCoefficient P D c.d.symm c.g c.c.symm b) (c.higgsLocal θ a) p b =
      mixedPseudo (fun _ => 0) (fun y => C.higgsCoeff hC i θ y a) p b := by
  let c := C.product hC i
  let G := dbarCoefficient P D c.d.symm c.g c.c.symm b
  let H := c.higgsLocal θ a
  let H' := fun y => C.higgsCoeff hC i θ y a
  have eg : G =ᶠ[𝓝 p] (fun _ => 0) := by
    filter_upwards [c.c.open_target.mem_nhds hp] with y hy
    exact C.canonical hC i hy b
  have eh : H =ᶠ[𝓝 p] H' := by
    filter_upwards [c.c.open_target.mem_nhds hp] with y hy
    exact (c.higgs_local_eq θ hy a).trans (C.expression hC i hy a).symm
  have ev (F F' : B × V → V) (e : F =ᶠ[𝓝 p] F') :
      (fun z => F (p.1,z)) =ᶠ[𝓝 p.2] fun z => F' (p.1,z) :=
    (continuousAt_const.prodMk continuousAt_id).eventually e
  have eb : (fun t => H (t,p.2)) =ᶠ[𝓝 p.1] fun t => H' (t,p.2) :=
    (continuousAt_id.prodMk continuousAt_const).eventually eh
  change mixedPseudo G H p b = mixedPseudo (fun _ => 0) H' p b
  simp only [mixedPseudo,fieldBracket,delta,eb.fderiv_eq,(ev _ _ eg).fderiv_eq,
    (ev _ _ eh).fderiv_eq,Prod.mk.eta,eh.eq_of_nhds,eg.eq_of_nhds]

theorem coefficient_relative (hθ : RelativeField θ)
    (hp : p ∈ (C.atPoint i).e.target) (a : B) :
    RelativeAt (fun y => C.higgsCoeff hC i θ y a) p := by
  let c := C.product hC i
  have h := c.higgs_relative hθ (c.c.map_target hp) a
  rw [c.c.right_inv hp] at h
  have e : (fun y => C.higgsCoeff hC i θ y a) =ᶠ[𝓝 p] c.higgsLocal θ a := by
    filter_upwards [c.c.open_target.mem_nhds hp] with y hy
    exact (C.expression hC i hy a).trans (c.higgs_local_eq θ hy a).symm
  exact ⟨h.real.congr_of_eventuallyEq e,
    h.fiber.congr_of_eventuallyEq ((continuousAt_const.prodMk continuousAt_id).eventually e)⟩

theorem section_graph (ho : IsOpen U) (hσ : C.LocalSection U σ) (hs : s ∈ U)
    (hi : σ s ∈ (C.atPoint i).e.source) :
    let c := C.product hC i
    let g := fun t => c.c (σ (c.d.symm t))
    DifferentiableAt ℂ g (c.d s) ∧
      g (c.d s) = c.c (σ s) ∧
      ∀ᶠ t in 𝓝 (c.d s), (g t).1 = t := by
  let c := C.product hC i
  let g := fun t => c.c (σ (c.d.symm t))
  have hd : s ∈ c.d.source := (hσ.1 s hs) ▸ (c.over _ hi).1
  have ht := c.d.map_source hd
  have hh : DifferentiableAt ℂ g (c.d s) := by
    have hd' : c.d.symm (c.d s) = s := c.d.left_inv hd
    have he := (c.inv_hol ht).mdifferentiableAt two_ne_zero
    let t := c.d s
    let d' := c.d.symm
    have m := C.toCover.manifold
    let _ := C.toCover.charts
    let _ : IsManifold IT 1 X := m
    have d : MDifferentiableAt IC IT σ s :=
      (show MDifferentiableOn IC IT σ U from hσ.2).mdifferentiableAt (ho.mem_nhds hs)
    have dc : MDifferentiableAt IT IT (chartAt (B × V) i) (σ s) :=
      mdifferentiableAt_atlas (chart_mem_atlas _ _) hi
    apply mdifferentiableAt_iff_differentiableAt.mp
    have dc' : MDifferentiableAt IC IT ((chartAt (B × V) i) ∘ σ) (d' t) := by
      rw [show d' t = s from hd']
      exact dc.comp s d
    exact dc'.comp _ he
  have e : g (c.d s) = c.c (σ s) := by unfold g; rw [c.d.left_inv hd]
  refine ⟨hh,e,?_⟩
  have hu : ∀ᶠ t in 𝓝 (c.d s), c.d.symm t ∈ U := by
    apply (c.d.symm.continuousAt ht).eventually
    rw [c.d.left_inv hd]
    exact ho.mem_nhds hs
  have hv : ∀ᶠ t in 𝓝 (c.d s), σ (c.d.symm t) ∈ c.c.source := by
    have hc : ContinuousAt σ s := by
      let _ := C.toCover.charts
      exact (show MDifferentiableOn IC IT σ U from hσ.2).continuousOn.continuousAt
        (ho.mem_nhds hs)
    have h : ∀ᶠ y in 𝓝 (c.d.symm (c.d s)), σ y ∈ c.c.source := by
      rw [c.d.left_inv hd]
      exact hc.eventually (c.c.open_source.mem_nhds hi)
    exact (c.d.symm.continuousAt ht).eventually h
  filter_upwards [hu,hv,c.d.open_target.mem_nhds ht] with t hu' hv' ht'
  exact (c.over _ hv').2.trans ((congrArg c.d (hσ.1 _ hu')).trans (c.d.right_inv ht'))

theorem restrictions_of_zero (hθ : RelativeField θ) (h : C.MixedZero hC θ)
    (ho : IsOpen U) (hσ : C.LocalSection U σ) : C.RestrictionHolomorphic hC θ U σ := by
  intro i s hs hi
  let c := C.product hC i
  let g := fun t => c.c (σ (c.d.symm t))
  obtain ⟨dg,he,hg⟩ := C.section_graph hC i ho hσ hs hi
  have hp : (c.d s,(g (c.d s)).2) ∈ c.c.target := by
    have hz : (g (c.d s)).1 = c.d s := hg.self_of_nhds
    change g (c.d s) = c.c (σ s) at he
    have h' : g (c.d s) ∈ c.c.target := by rw [he]; exact c.c.map_source hi
    have e : g (c.d s) = (c.d s,(g (c.d s)).2) := Prod.ext hz rfl
    exact e ▸ h'
  apply differentiableAt_of_columns
  intro a
  have hr := C.coefficient_relative hC i hθ hp a
  have hz (b : B) := (C.mixed_read hC i θ hp a b).symm.trans (h i _ hp a b)
  have hh := (mixed_vanish_iff hr.real hr.fiber).mp hz (fun t => (g t).2) rfl dg.snd
  apply hh.congr_of_eventuallyEq
  filter_upwards [hg] with t ht
  exact congrArg (fun p => C.higgsCoeff hC i θ p a) (Prod.ext ht rfl)

/-- The chart slice produces a holomorphic local section through any
specified point of the total space. -/
theorem through (hp : p ∈ (C.atPoint i).e.target) :
    let c := C.product hC i
    ∃ (U : Set S) (σ : S → X), IsOpen U ∧ c.d.symm p.1 ∈ U ∧ C.LocalSection U σ ∧
      σ (c.d.symm p.1) = c.c.symm p ∧
      ∀ᶠ t in 𝓝 p.1, c.c (σ (c.d.symm t)) = (t,p.2) := by
  let c := C.product hC i
  have ht : p.1 ∈ c.d.target := by
    have h := c.over _ (c.c.map_target hp)
    have hh := h.2
    rw [c.c.right_inv hp] at hh
    rw [hh]
    exact c.d.map_source h.1
  let U := {s : S | s ∈ c.d.source ∧ (c.d s,p.2) ∈ c.c.target}
  let σ := fun s => c.c.symm (c.d s,p.2)
  refine ⟨U,σ,?_,⟨c.d.map_target ht,by rw [c.d.right_inv ht]; exact hp⟩,⟨?_,?_⟩,?_,?_⟩
  · apply isOpen_iff_mem_nhds.mpr
    intro s hs
    have h : ContinuousAt (fun y => (c.d y,p.2)) s :=
      (c.d.continuousAt hs.1).prodMk continuousAt_const
    exact inter_mem (c.d.open_source.mem_nhds hs.1) (h.eventually (c.c.open_target.mem_nhds hs.2))
  · intro s hs
    exact (c.projection hs.2).trans (c.d.left_inv hs.1)
  · intro s hs
    have hd := (c.base_hol hs.1).mdifferentiableAt two_ne_zero
    have hj : MDifferentiableAt IC IT (fun y => (c.d y,p.2)) s :=
      hd.prodMk_space mdifferentiableAt_const
    let y := (c.d s,p.2)
    have m := C.toCover.manifold
    let _ := C.toCover.charts
    let _ : IsManifold IT 1 X := m
    have he : MDifferentiableAt IT IT (chartAt (B × V) i).symm y :=
      mdifferentiableAt_atlas_symm (chart_mem_atlas _ _) hs.2
    exact (he.comp s hj).mdifferentiableWithinAt
  · unfold σ
    rw [c.d.right_inv ht]
  · have ht' : ContinuousAt (fun t : B => (t,p.2)) p.1 :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [c.d.open_target.mem_nhds ht,
      ht'.eventually (c.c.open_target.mem_nhds hp)] with t h h'
    unfold σ
    rw [c.d.right_inv h]
    exact c.c.right_inv h'

/-- Corollary 2.27, with actual holomorphic sections over open subsets. -/
theorem mixed_zero_iff (hθ : RelativeField θ) :
    C.MixedZero hC θ ↔ ∀ (U : Set S) (σ : S → X), IsOpen U → C.LocalSection U σ →
      C.RestrictionHolomorphic hC θ U σ := by
  refine ⟨fun h _ _ => C.restrictions_of_zero hC hθ h,?_⟩
  intro h i p hp a b
  let c := C.product hC i
  obtain ⟨U,σ,ho,hs,hσ,he,hg⟩ := C.through hC i hp
  have ht : p.1 ∈ c.d.target := by
    have hy := c.over _ (c.c.map_target hp)
    have hh := hy.2
    rw [c.c.right_inv hp] at hh
    rw [hh]
    exact c.d.map_source hy.1
  have hsrc : σ (c.d.symm p.1) ∈ c.c.source := by rw [he]; exact c.c.map_target hp
  have hz := h U σ ho hσ i _ hs hsrc
  change DifferentiableAt ℂ (fun t => C.higgsCoeff hC i θ (c.c (σ (c.d.symm t))))
    (c.d (c.d.symm p.1)) at hz
  rw [c.d.right_inv ht] at hz
  have d : DifferentiableAt ℂ (fun t => C.higgsCoeff hC i θ (t,p.2) a) p.1 := by
    apply (hz.clm_apply (differentiableAt_const a)).congr_of_eventuallyEq
    filter_upwards [hg] with y hy
    exact congrArg (fun z => C.higgsCoeff hC i θ z a) hy.symm
  have hr := C.coefficient_relative hC i hθ hp a
  have e := mixed_on_holomorphic (differentiableAt_const (𝕜 := ℂ) (x := p.1) p.2)
    hr.real hr.fiber b
  refine (C.mixed_read hC i θ hp a b).trans (e.symm.trans ?_)
  rw [NonlinearHodge.PaperGeometry.LocalDolbeault.dbar_eq_zero_of_differentiableAt d]
  simp

/-- The holomorphic part of the Higgs equations suffices. -/
theorem restrictions_of_higgs (hθ : (realHiggs P θ).Integrable C.toCover)
    (ho : IsOpen U) (hσ : C.LocalSection U σ) : C.RestrictionHolomorphic hC θ U σ := by
  intro i s hs hi
  obtain ⟨dg,he,_⟩ := C.section_graph hC i ho hσ hs hi
  have dh := C.holomorphic hC i hθ ((C.atPoint i).e.map_source hi)
  let c := C.product hC i
  let g := fun t => c.c (σ (c.d.symm t))
  have d : DifferentiableAt ℂ (C.higgsCoeff hC i θ) (g (c.d s)) := by
    change g (c.d s) = c.c (σ s) at he
    rw [he]
    exact dh.differentiableAt two_ne_zero
  exact d.comp _ dg

/-- No compatible product atlas has to be supplied. -/
theorem restriction_criterion (hi : BracketClosed B V (antiPlane P D))
    (hθ : RelativeField θ) :
    ∃ (F : BaseCover (dolbeaultJ P D)) (hF : F.toCover.Smooth),
      (F.MixedZero hF θ ↔ ∀ (U : Set S) (σ : S → X), IsOpen U → F.LocalSection U σ →
        F.RestrictionHolomorphic hF θ U σ) := by
  obtain ⟨F,hF⟩ := DolbeaultModel.base_atlas P D hi
  exact ⟨F,hF,F.mixed_zero_iff hF hθ⟩

end NonlinearBKNMorphism.Graphs.BaseCover
