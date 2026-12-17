import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedRadialTransport
import ComplexFiberBundle.Geometry.KahlerFibrations.FrameBundleTopology
import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrameGroups
import ComplexFiberBundle.Geometry.KahlerFibrations.SmoothCscKTransport
import Batteries.Tactic.OpenPrivate
import ComplexFiberBundle.Geometry.ChernConnections.ReductionUnitaryCharts

noncomputable section
open Filter Set
open scoped ContDiff Topology Manifold
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y S X : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [TopologicalSpace S] [TopologicalSpace X]
  {ι : Type*} {L : LineAtlas n Y ι} {f : X → S}

local notation "Z" => Coord n

/-- Two forms are compared by an actual liftable biholomorphism. -/
def Matches (L : LineAtlas n Y ι) (η η' : Forms n Y) : Prop :=
  ∃ g ∈ polarizedGroup L, pull g η' = η

theorem Matches.refl (L : LineAtlas n Y ι) (η : Forms n Y) : Matches L η η :=
  ⟨1,(polarizedGroup L).one_mem,pull_one _⟩

theorem Matches.symm {η ρ : Forms n Y} (h : Matches L η ρ) : Matches L ρ η := by
  obtain ⟨g,hg,rfl⟩ := h
  exact ⟨g⁻¹,(polarizedGroup L).inv_mem hg,by rw [← pull_mul,mul_inv_cancel,pull_one]⟩

theorem Matches.trans {η ρ τ : Forms n Y} (h : Matches L η ρ) (h' : Matches L ρ τ) :
    Matches L η τ := by
  obtain ⟨g,hg,rfl⟩ := h
  obtain ⟨k,hk,hk'⟩ := h'
  exact ⟨k*g,(polarizedGroup L).mul_mem hk hg,by rw [pull_mul,hk']⟩

/-- Propagate the orbit of a reference fiber over each connected component.
No path in the ambient space of cscK metrics is presupposed. -/
theorem matches_on_component {η : S → Forms n Y}
    (h : ∀ s, ∀ᶠ t in 𝓝 s, Matches L (η s) (η t))
    {s t : S} (ht : t ∈ connectedComponent s) : Matches L (η s) (η t) := by
  let D := {u : S | Matches L (η s) (η u)}
  have ho : IsOpen D := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro u hu
    filter_upwards [h u] with z hz
    exact Matches.trans hu hz
  have hc : IsClosed D := by
    refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_)
    intro u hu
    filter_upwards [h u] with z hz
    exact fun h' => hu (Matches.trans h' hz.symm)
  have hs : s ∈ D := Matches.refl _ _
  exact (show IsClopen D from ⟨hc,ho⟩).connectedComponent_subset hs ht

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [ChartedSpace B S]

/-- Joint smoothness for a family in the automorphism group. -/
def SmoothFamily (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B] [ChartedSpace B S]
    (a : S → Bihol n Y) (U : Set S) : Prop :=
  ∀ s ∈ U, ∀ y : Y,
    ContMDiffAt ((𝓘(ℝ,B)).prod (𝓘(ℝ,Z))) 𝓘(ℝ,Z) ∞
      (fun p : S × Y => (a p.1).e p.2) (s,y) ∧
    ContMDiffAt ((𝓘(ℝ,B)).prod (𝓘(ℝ,Z))) 𝓘(ℝ,Z) ∞
      (fun p : S × Y => (a p.1).e.symm p.2) (s,y)

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem SmoothFamily.mul {U : Set S} {a b : S → Bihol n Y} (ha : SmoothFamily B a U)
    (hb : SmoothFamily B b U) : SmoothFamily B (fun x => a x * b x) U := by
  intro x hx y
  have hp : ContMDiffAt ((𝓘(ℝ,B)).prod (𝓘(ℝ,Z))) 𝓘(ℝ,B) ∞
      (Prod.fst : S × Y → S) (x,y) := contMDiffAt_fst
  exact ⟨(ha x hx _).1.comp (x,y) (hp.prodMk (hb x hx y).1),
    (hb x hx _).2.comp (x,y) (hp.prodMk (ha x hx y).2)⟩

open private real_map from ComplexFiberBundle.Geometry.ChernConnections.ReductionUnitaryCharts

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem SmoothFamily.const [IsManifold 𝓘(ℂ,Z) ⊤ Y] [T2Space Y] [SecondCountableTopology Y]
    (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B] [ChartedSpace B S]
    (U : Set S) (g : Bihol n Y) : SmoothFamily B (fun _ => g) U := by
  let M : ComplexManifold.{0} := { carrier := Y, model := Z }
  intro x _ y
  have h : ContMDiffAt ((𝓘(ℝ,B)).prod (𝓘(ℝ,Z))) 𝓘(ℝ,Z) ∞
      (Prod.snd : S × Y → Y) (x,y) := contMDiffAt_snd
  let g₁ : ComplexManifold.HolomorphicMap M M := ⟨g.e,g.hol⟩
  let g₂ : ComplexManifold.HolomorphicMap M M := ⟨g.e.symm,g.invHol⟩
  exact ⟨(real_map (A := M) (B := M) (g₁.contMDiff_infty y)).comp (x,y) h,
    (real_map (A := M) (B := M) (g₂.contMDiff_infty y)).comp (x,y) h⟩

/-- The local expressions of a smooth fiber metric. On the open base
chart the polarizing class and the scalar condition are imposed fiberwise. -/
structure CscKFamily (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [ChartedSpace B S] (L : LineAtlas n Y ι) (U : Set S) (η : S → Forms n Y) : Prop where
  kahler : ∀ s ∈ U, Kahler (η s)
  polarized : ∀ s ∈ U, InChernClass L (η s)
  scalar_eq : ∀ s ∈ U, ∃ c : ℝ, ∀ d : Patch n Y, ∀ z ∈ d.dom, CscK.scalar (η s d) z = c
  smooth : ∀ s ∈ U, ∀ d : Patch n Y,
    ContDiffOn ℝ ∞ (fun q : B × Z => η ((chartAt B s).symm q.1) d q.2)
      (((chartAt B s).target ∩ (chartAt B s).symm ⁻¹' U) ×ˢ d.dom)

variable [FiniteDimensional ℝ B] [IsManifold 𝓘(ℝ,B) ∞ S]
  [IsManifold 𝓘(ℂ,Coord n) ⊤ Y] [T2Space Y] [SecondCountableTopology Y] [CompactSpace Y]

omit [SecondCountableTopology Y] in
/-- Local transport, expressed as a family of actual polarized automorphisms
in both the forward and inverse directions. -/
theorem CscKFamily.local_change {U : Set S} {η : S → Forms n Y}
    (h : CscKFamily B L U η) (ho : IsOpen U) (s : S) (hs : s ∈ U) :
    ∃ (V : Set S) (a : S → Bihol n Y),
      IsOpen V ∧ s ∈ V ∧ V ⊆ U ∧ SmoothFamily B a V ∧
        ∀ t ∈ V, a t ∈ polarizedGroup L ∧ pull (a t) (η t) = η s := by
  let e := chartAt B s
  have h₀ : s ∈ e.source := mem_chart_source B s
  let W := e.target ∩ e.symm ⁻¹' U
  have hW : IsOpen W := e.symm.isOpen_inter_preimage ho
  have hz : e s ∈ W := ⟨e.map_source h₀, by change e.symm (e s) ∈ U; rwa [e.left_inv h₀]⟩
  obtain ⟨D,hD,hz',hsub,a,ha,hsm,hinv⟩ :=
    radialTransport hW (fun x => η (e.symm x)) (h.smooth s hs)
      (fun _ hx => h.kahler _ hx.2) (fun _ hx => h.polarized _ hx.2)
      (fun _ hx => h.scalar_eq _ hx.2) (e s) hz
  let V := e.source ∩ e ⁻¹' D
  have hV : IsOpen V := e.isOpen_inter_preimage hD
  have hsub' : V ⊆ U := by
    intro t ht
    have hu : e.symm (e t) ∈ U := (hsub ht.2).2
    rwa [e.left_inv ht.1] at hu
  refine ⟨V,a ∘ e,hV,⟨h₀,hz'⟩,hsub',?_,?_⟩
  · intro t ht y
    have hd : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ e t :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas s) ht.1
    have hq : ContMDiffAt ((𝓘(ℝ,B)).prod (𝓘(ℝ,Z))) ((𝓘(ℝ,B)).prod (𝓘(ℝ,Z))) ∞
        (fun p : S × Y => (e p.1,p.2)) (t,y) :=
      (hd.comp (t,y) contMDiffAt_fst).prodMk contMDiffAt_snd
    have hd' : D ×ˢ (Set.univ : Set Y) ∈ 𝓝 (e t,y) :=
      (hD.prod isOpen_univ).mem_nhds ⟨ht.2,mem_univ _⟩
    exact ⟨(hsm.contMDiffAt hd').comp (t,y) hq,(hinv.contMDiffAt hd').comp (t,y) hq⟩
  · intro t ht
    have he := ha (e t) ht.2
    rw [e.left_inv ht.1,e.left_inv h₀] at he
    exact he

/-- A smooth relative cscK metric is specified by its pullbacks to each
product. The transition equality is imposed on the actual frame changes. -/
structure RelativeMetric (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [ChartedSpace B S] (L : LineAtlas n Y ι)
    (A : FrameAtlas (evalGroup (polarizedGroup L)) f) where
  form : S → S → Forms n Y
  family : ∀ i, CscKFamily B L (A.U i) (form i)
  compatible : ∀ i j, ∀ s ∈ A.U i ∩ A.U j, ∀ g ∈ polarizedGroup L,
    (∀ y, A.j i s (g.e y) = A.j j s y) → pull g (form i s) = form j s

variable {A : FrameAtlas (evalGroup (polarizedGroup L)) f}

omit [SecondCountableTopology Y] in
theorem RelativeMetric.related (m : RelativeMetric B L A)
    {s t : S} (ht : t ∈ connectedComponent s) :
    Matches L (m.form s s) (m.form t t) := by
  apply matches_on_component (η := fun i => m.form i i) _ ht
  intro i
  obtain ⟨V,a,ho,hi,hsub,_,ha⟩ := (m.family i).local_change (A.hU i) i (A.hcover i)
  filter_upwards [ho.mem_nhds hi] with j hj
  obtain ⟨g,hg⟩ := A.ht j i j ⟨A.hcover j,hsub hj⟩
  exact Matches.trans ⟨a j,ha j hj⟩
    ⟨g.val,g.property,m.compatible j i j ⟨A.hcover j,hsub hj⟩ g.val g.property hg⟩

/-- A unitary change of the given local frame based at every point. -/
structure Corrections (m : RelativeMetric B L A) (η : Forms n Y) where
  V : S → Set S
  a : S → S → Bihol n Y
  isOpen : ∀ i, IsOpen (V i)
  mem : ∀ i, i ∈ V i
  sub : ∀ i, V i ⊆ A.U i
  smooth : ∀ i, SmoothFamily B (a i) (V i)
  lift : ∀ i, ∀ t ∈ V i, a i t ∈ polarizedGroup L
  iso : ∀ i, ∀ t ∈ V i, pull (a i t) (m.form i t) = η

theorem RelativeMetric.corrections (m : RelativeMetric B L A) (η : Forms n Y)
    (href : ∀ i : S, ∃ s, i ∈ connectedComponent s ∧ Matches L η (m.form s s)) :
    Nonempty (Corrections m η) := by
  classical
  have h (i : S) : ∃ (V : Set S) (a : S → Bihol n Y), IsOpen V ∧ i ∈ V ∧ V ⊆ A.U i ∧
      SmoothFamily B a V ∧ (∀ t ∈ V, a t ∈ polarizedGroup L) ∧
      ∀ t ∈ V, pull (a t) (m.form i t) = η := by
    obtain ⟨s,hi,hη⟩ := href i
    obtain ⟨g,hg,he⟩ := hη.trans (m.related hi)
    obtain ⟨V,a,ho,hV,hsub,hs,ha⟩ := (m.family i).local_change (A.hU i) i (A.hcover i)
    refine ⟨V,fun t => a t * g,ho,hV,hsub,hs.mul (SmoothFamily.const B V g),?_,?_⟩
    · exact fun t ht => (polarizedGroup L).mul_mem (ha t ht).1 hg
    · intro t ht
      rw [pull_mul,(ha t ht).2,he]
  choose V a ho hi hu hs hl hm using h
  exact ⟨⟨V,a,ho,hi,hu,hs,hl,hm⟩⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
