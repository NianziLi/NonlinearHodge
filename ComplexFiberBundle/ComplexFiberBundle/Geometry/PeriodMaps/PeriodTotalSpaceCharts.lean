import ComplexFiberBundle.Geometry.PeriodMaps.PeriodHolomorphicAtlas
import ComplexFiberBundle.Geometry.PeriodMaps.PeriodVerticalDifferential

noncomputable section
open Set Filter
open scoped Topology
namespace NzLean.VariationNonabelianHodgeStructure.PeriodCharts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

/-- Points of a vector bundle in arbitrary pointwise labels. No product
topology on those labels is used. -/
structure LPoint (Y G : Type*) where
  base : Y
  val : G

section Generic
variable {Y M J G : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  (A : HAtlas Y M J) (tr : J → Y → G ≃ G)

def liftChart (i : J) : PartialEquiv (LPoint Y G) (M × G) where
  toFun p := (A.chart i p.base, tr i p.base p.val)
  invFun z := ⟨(A.chart i).symm z.1, (tr i ((A.chart i).symm z.1)).symm z.2⟩
  source := {p | p.base ∈ (A.chart i).source}
  target := {z | z.1 ∈ (A.chart i).target}
  map_source' _ h := (A.chart i).map_source h
  map_target' _ h := (A.chart i).map_target h
  left_inv' := by
    rintro ⟨y,v⟩ hy
    change LPoint.mk ((A.chart i).symm (A.chart i y))
      ((tr i ((A.chart i).symm (A.chart i y))).symm (tr i y v)) = _
    rw [(A.chart i).left_inv hy,Equiv.symm_apply_apply]
  right_inv' := by
    intro z hz
    change (A.chart i ((A.chart i).symm z.1),
      tr i ((A.chart i).symm z.1) ((tr i ((A.chart i).symm z.1)).symm z.2)) = _
    rw [(A.chart i).right_inv hz,Equiv.apply_symm_apply]

def LinearChange : Prop :=
  ∀ i j z, z ∈ (A.chart i).target → (A.chart i).symm z ∈ (A.chart j).source →
    ∀ v : G, DifferentiableAt ℂ (fun w : M × G =>
      tr j ((A.chart i).symm w.1) ((tr i ((A.chart i).symm w.1)).symm w.2)) (z,v)

/-- Bundle atlas with base changes and linear fiber changes. -/
def liftedAtlas (h : LinearChange A tr) : HAtlas (LPoint Y G) (M × G) J where
  chart := liftChart A tr
  cover p := A.cover p.base
  overlap i j := (A.overlap i j).preimage continuous_fst
  hol := by
    intro i j z hz hj
    have h₁ : DifferentiableAt ℂ (fun w : M × G =>
        A.chart j ((A.chart i).symm w.1)) z :=
      (A.hol i j z.1 hz hj).comp z differentiableAt_fst
    exact h₁.prodMk (h i j z.1 hz hj z.2)

/-- A holomorphic atlas specified by genuine open coordinate maps. -/
def atlasFromOpen [TopologicalSpace Y] (e : J → OpenPartialHomeomorph Y M)
    (hc : ∀ y, ∃ i, y ∈ (e i).source)
    (hh : ∀ i j z, z ∈ (e i).target → (e i).symm z ∈ (e j).source →
      DifferentiableAt ℂ (fun w => e j ((e i).symm w)) z) : HAtlas Y M J where
  chart i := (e i).toPartialEquiv
  cover := hc
  overlap i j := ((e i).symm.trans (e j)).open_source
  hol := hh

end Generic

variable {S E I : Type*} {k : ℕ} [TopologicalSpace S] [TopologicalSpace (Point S k)]
  [NormedAddCommGroup E] [NormedSpace ℂ E] (V : Variation S E I k)

namespace Variation

/-- The charts of the period quotient, retaining the frame index. -/
structure Sheet where
  id : I
  e : OpenPartialHomeomorph (OrbitSpace V.fiber) (E × D k)
  chart : (V.ch id).IsPeriodChart e

def linearAtlas : HAtlas (Point S k) (E × D k) I :=
  atlasFromOpen (fun i => (V.ch i).coord)
    (fun x => by
      obtain ⟨i,hi⟩ := V.cover x.base
      exact ⟨i,((V.ch i).source_iff x).mpr hi⟩)
    V.bHol

theorem sheetCover (y : OrbitSpace V.fiber) :
    ∃ i : Sheet V, y ∈ i.e.source := by
  obtain ⟨e,hy,i,he⟩ := V.cover_orbit y
  exact ⟨⟨i,e,he⟩,hy⟩

def torusAtlas : HAtlas (OrbitSpace V.fiber) (E × D k) (Sheet V) :=
  atlasFromOpen (fun i => i.e) V.sheetCover
    (fun i j _ hz hj => ((V.ch i.id).lift_change (V.ch j.id) (V.bHol i.id j.id)
      i.chart j.chart hz hj).1)

def linearF (i : I) (x : Point S k) : D k ≃ D k := ((V.ch i).ff x.base).toEquiv

def torusF (i : Sheet V) (y : OrbitSpace V.fiber) : D k ≃ D k :=
  ((V.ch i.id).ff (orbitBase V.fiber y)).toEquiv

theorem linearF_change : LinearChange V.linearAtlas V.linearF := by
  intro i j z hz hj u
  have h₁ := ((V.ch i).target_iff z).mp hz
  have h₂ := ((V.ch j).source_iff _).mp hj
  change ((V.ch i).coord.symm z).base ∈ (V.ch j).base.source at h₂
  rw [(V.ch i).coord_base hz] at h₂
  have hp : DifferentiableAt ℂ
      (fun w : (E × D k) × D k => (w.1.1,w.2)) (z,u) :=
    (differentiableAt_fst.fst).prodMk differentiableAt_snd
  apply ((V.fHol i j z.1 h₁ h₂ u).comp (z,u) hp).congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt.eventually_mem
    ((V.ch i).coord.open_target.mem_nhds hz)] with w hw
  change (V.ch j).ff ((V.ch i).coord.symm w.1).base
    (((V.ch i).ff ((V.ch i).coord.symm w.1).base).symm w.2) = _
  rw [(V.ch i).coord_base hw]
  rfl

theorem torusF_change : LinearChange V.torusAtlas V.torusF := by
  intro i j z hz hj u
  have h₁ := ((V.ch i.id).target_iff z).mp (i.chart.1 hz)
  have h₂ := (V.ch j.id).base_of_source j.chart hj
  change orbitBase V.fiber (i.e.symm z) ∈ (V.ch j.id).base.source at h₂
  rw [(V.ch i.id).base_of_target i.chart hz] at h₂
  have hp : DifferentiableAt ℂ
      (fun w : (E × D k) × D k => (w.1.1,w.2)) (z,u) :=
    (differentiableAt_fst.fst).prodMk differentiableAt_snd
  apply ((V.fHol i.id j.id z.1 h₁ h₂ u).comp (z,u) hp).congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt.eventually_mem
    (i.e.open_target.mem_nhds hz)] with w hw
  change (V.ch j.id).ff (orbitBase V.fiber (i.e.symm w.1))
    (((V.ch i.id).ff (orbitBase V.fiber (i.e.symm w.1))).symm w.2) = _
  rw [(V.ch i.id).base_of_target i.chart hw]
  rfl

/-- F ⊕ B, with the simultaneous F and B frame. -/
def sumAtlas := liftedAtlas V.linearAtlas V.linearF V.linearF_change

/-- F ×ₛ A, using the pullback frame of F. -/
def productAtlas := liftedAtlas V.torusAtlas V.torusF V.torusF_change

end Variation

end NzLean.VariationNonabelianHodgeStructure.PeriodCharts
end
