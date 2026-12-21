import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianDifferential
import NonlinearBKNMorphism.Geometry.Correspondence.FormContinuity

/-!
# Smooth base change by an arbitrary smooth map

Lemma 5.6. Use the actual smooth bundle chart of the second factor,
retain the first factor as the new base, and evaluate the old base
coordinate using the given map. The construction does not require
the base change to have constant rank.
-/

open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21
open NonlinearBKNMorphism.Graphs.ComplexCoordinates
open Filter Set

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.Cartesian

universe u v w z a

variable {D B V : Type u} {M : Type a} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ,D) ∞ M]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]

  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]

variable (P : ComplexFiberBundleOver B V X S Y) (p : M → S)
    (hp : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,B) ∞ p)

local instance baseRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance smoothBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

local notation "IM" => 𝓘(ℝ,D)
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IE" => 𝓘(ℝ,D × V)
local notation "IS" => 𝓘(ℝ,B)

namespace PullChart

variable (t : Cartesian p P.f)

def fiber : Products.AdaptedSmooth P t.val.2 (p t.val.1) :=
  Classical.choice (Products.adaptedSmooth_exists P t.val.2 _ t.property.symm)

def source (D : Type u) [NormedAddCommGroup D] [NormedSpace ℝ D] [ChartedSpace D M]
    (t : Cartesian p P.f) : Set (Cartesian p P.f) :=
  {z | z.val.1 ∈ (chartAt D t.val.1).source ∧ z.val.2 ∈ (fiber P p t).a.source}

def read (D : Type u) [NormedAddCommGroup D] [NormedSpace ℝ D] [ChartedSpace D M]
    (t : Cartesian p P.f) (z : M × X) : D × V :=
  (chartAt D t.val.1 z.1, ((fiber P p t).a z.2).2)

def param (r : D × V) : B × V := ((chartAt B (p t.val.1)) (p ((chartAt D t.val.1).symm r.1)), r.2)
def target : Set (D × V) :=
  {r | r.1 ∈ (chartAt D t.val.1).target ∧ p ((chartAt D t.val.1).symm r.1) ∈ (chartAt B (p t.val.1)).source ∧ param P p t r ∈ (fiber P p t).a.target}
def decode (r : D × V) : M × X := ((chartAt D t.val.1).symm r.1,(fiber P p t).a.symm (param P p t r))

omit [IsManifold 𝓘(ℝ,D) ∞ M] in
theorem maps {z : Cartesian p P.f} (hz : z ∈ (source P p D t)) : (read P p D t) z.val ∈ (target (D := D) P p t) := by
  obtain ⟨ha,hb⟩ := (fiber P p t).over _ hz.2
  refine ⟨(chartAt D t.val.1).map_source hz.1,?_,?_⟩
  · change p ((chartAt D t.val.1).symm ((chartAt D t.val.1) z.val.1)) ∈ (chartAt B (p t.val.1)).source
    rwa [(chartAt D t.val.1).left_inv hz.1,z.property]
  · change ((chartAt B (p t.val.1)) (p ((chartAt D t.val.1).symm ((chartAt D t.val.1) z.val.1))), ((fiber P p t).a z.val.2).2) ∈ (fiber P p t).a.target
    rw [(chartAt D t.val.1).left_inv hz.1,z.property,← hb]
    exact (fiber P p t).a.map_source hz.2

omit [IsManifold 𝓘(ℝ,D) ∞ M] [NormedSpace ℝ D] in
theorem agree {r : D × V} (hr : r ∈ (target (D := D) P p t)) : p (decode P p t r).1 = P.f (decode P p t r).2 := by
  obtain ⟨hv,he⟩ := (fiber P p t).over _ ((fiber P p t).a.map_target hr.2.2)
  apply (chartAt B (p t.val.1)).injOn hr.2.1 hv
  exact (congrArg Prod.fst ((fiber P p t).a.right_inv hr.2.2)).symm.trans he

open Classical in
def write (r : D × V) : Cartesian p P.f :=
  if h : r ∈ (target (D := D) P p t) then ⟨decode P p t r,agree P p t h⟩ else t

omit [IsManifold 𝓘(ℝ,D) ∞ M] [NormedSpace ℝ D] in
theorem write_val {r : D × V} (hr : r ∈ (target (D := D) P p t)) :
    (write P p t r).val = decode P p t r := by simp [write,hr]

include hp in
private theorem smooth_param {r : D × V} (hr : r ∈ (target (D := D) P p t)) :
    ContMDiffAt IE IX ∞ (param P p t) r := by
  have ha : ContMDiffAt IE IM ∞ Prod.fst r := contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst
  have hb : ContMDiffAt IE 𝓘(ℝ,V) ∞ Prod.snd r := contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
  have h₁ := (contMDiffOn_chart_symm (I := IM) (x := t.val.1) (n := ∞)).contMDiffAt
    ((chartAt D t.val.1).open_target.mem_nhds hr.1)
  have h₂ := (contMDiffOn_chart (I := IS) (x := p t.val.1) (n := ∞)).contMDiffAt
    ((chartAt B (p t.val.1)).open_source.mem_nhds hr.2.1)
  exact (h₂.comp r ((hp _).comp r (h₁.comp r ha))).prodMk_space hb

include hp in
private theorem open_target : IsOpen (target (D := D) P p t) := by
  rw [isOpen_iff_mem_nhds]
  intro r hr
  have h₁ := ((chartAt D t.val.1).continuousAt_symm hr.1).comp (x := r) continuousAt_fst
  have h₂ := (hp _).continuousAt.comp h₁
  exact inter_mem (continuousAt_fst.preimage_mem_nhds ((chartAt D t.val.1).open_target.mem_nhds hr.1))
    (inter_mem (h₂.preimage_mem_nhds ((chartAt B (p t.val.1)).open_source.mem_nhds hr.2.1))
      ((smooth_param P p hp t hr).continuousAt.preimage_mem_nhds
        ((fiber P p t).a.open_target.mem_nhds hr.2.2)))

include hp in
private theorem smooth_decode {r : D × V} (hr : r ∈ (target (D := D) P p t)) :
    ContMDiffAt IE ((IM).prod IX) ∞ (decode P p t) r := by
  have ha : ContMDiffAt IE IM ∞ Prod.fst r := contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst
  have h₁ := (contMDiffOn_chart_symm (I := IM) (x := t.val.1) (n := ∞)).contMDiffAt
    ((chartAt D t.val.1).open_target.mem_nhds hr.1)
  have h₂ := (fiber P p t).backward.contMDiffAt ((fiber P p t).a.open_target.mem_nhds hr.2.2)
  exact (h₁.comp r ha).prodMk (h₂.comp r (smooth_param P p hp t hr))

private theorem smooth_read {z : M × X} (hz : z.1 ∈ (chartAt D t.val.1).source ∧ z.2 ∈ (fiber P p t).a.source) :
    ContMDiffAt ((IM).prod IX) IE ∞ (read P p D t) z := by
  have h₁ := (contMDiffOn_chart (I := IM) (x := t.val.1) (n := ∞)).contMDiffAt
    ((chartAt D t.val.1).open_source.mem_nhds hz.1)
  have h₂ := (fiber P p t).forward.contMDiffAt ((fiber P p t).a.open_source.mem_nhds hz.2)
  have hb : ContMDiffAt IX 𝓘(ℝ,V) ∞ Prod.snd ((fiber P p t).a z.2) :=
    contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
  exact (h₁.comp z contMDiffAt_fst).prodMk_space
    ((hb.comp z.2 h₂).comp z contMDiffAt_snd)

include hp in
private theorem smooth_write {r : D × V} (hr : r ∈ (target (D := D) P p t)) :
    ContMDiffAt IE ((IM).prod IX) ∞ (Subtype.val ∘ write P p t) r := by
  apply (smooth_decode P p hp t hr).congr_of_eventuallyEq
  filter_upwards [(open_target P p hp t).eventually_mem hr] with y hy
  exact write_val P p t hy

def chart (hp : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,B) ∞ p) (t : Cartesian p P.f) :
    OpenPartialHomeomorph (Cartesian p P.f) (D × V) where
  toFun := read P p D t ∘ Subtype.val
  invFun := write P p t
  source := source P p D t
  target := target P p t
  map_source' _ h := maps P p t h
  map_target' r hr := by
    change (write P p t r).val.1 ∈ (chartAt D t.val.1).source ∧
      (write P p t r).val.2 ∈ (fiber P p t).a.source
    rw [write_val P p t hr]
    exact ⟨(chartAt D t.val.1).map_target hr.1,(fiber P p t).a.map_target hr.2.2⟩
  left_inv' z hz := by
    apply Subtype.ext
    rw [Function.comp_apply,write_val P p t (maps P p t hz)]
    apply Prod.ext
    · exact (chartAt D t.val.1).left_inv hz.1
    · let b := fiber P p t
      change b.a.symm (chartAt B (p t.val.1) (p ((chartAt D t.val.1).symm
        (chartAt D t.val.1 z.val.1))), (b.a z.val.2).2) = z.val.2
      rw [(chartAt D t.val.1).left_inv hz.1,z.property,← (b.over _ hz.2).2]
      exact b.a.left_inv hz.2
  right_inv' r hr := by
    change read P p D t (write P p t r).val = r
    rw [write_val P p t hr]
    have hs := congrArg Prod.snd ((fiber P p t).a.right_inv hr.2.2)
    exact Prod.ext ((chartAt D t.val.1).right_inv hr.1) hs
  open_source :=
    ((chartAt D t.val.1).open_source.preimage continuous_subtype_val.fst).inter
      ((fiber P p t).a.open_source.preimage continuous_subtype_val.snd)
  open_target := open_target P p hp t
  continuousOn_toFun z hz :=
    ((smooth_read P p t (z := z.val) hz).continuousAt.comp continuous_subtype_val.continuousAt).continuousWithinAt
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply continuous_induced_rng.mpr
    exact (continuousOn_iff_continuous_domRestrict.mp
      (show ContinuousOn (Subtype.val ∘ write P p t) (target (D := D) P p t) from
        fun _ hr => (smooth_write P p hp t hr).continuousAt.continuousWithinAt))

end PullChart

/-- A preferred atlas on the actual pullback with its subspace topology. -/
@[instance_reducible]
def atlas (hp : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,B) ∞ p) :
    ChartedSpace (D × V) (Cartesian p P.f) where
  chartAt := PullChart.chart P p hp
  atlas := range (PullChart.chart P p hp)
  mem_chart_source t := ⟨mem_chart_source _ _,(PullChart.fiber P p t).mem⟩
  chart_mem_atlas t := ⟨t,rfl⟩

theorem manifold :
    letI := atlas P p hp
    IsManifold IE ∞ (Cartesian p P.f) := by
  let _ := atlas P p hp
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨t,rfl⟩ ⟨u,rfl⟩ r hr
  have hs := PullChart.smooth_write P p hp t hr.1.1
  have hd := PullChart.smooth_read P p u
    (z := (PullChart.write P p t r).val) hr.1.2
  exact (contMDiffAt_iff_contDiffAt.mp (hd.comp r hs)).contDiffWithinAt

theorem smooth :
    letI := atlas P p hp
    Smooth D (B × V) (D × V) p P.f := by
  let _ := atlas P p hp
  apply Smooth.of_charts
  · intro t
    exact ⟨PullChart.read P p D t,
      PullChart.smooth_read P p t ⟨mem_chart_source _ _, (PullChart.fiber P p t).mem⟩,rfl⟩
  · intro t
    exact PullChart.smooth_write P p hp t
      ((PullChart.chart P p hp t).map_source (mem_chart_source _ _))

theorem submersion (x : X) : Function.Surjective (realD (B × V) B P.f x) := by
  obtain ⟨L⟩ := Graphs.horizontal_nonempty P
  exact fun b => ⟨L.lift x b,L.base x b⟩

variable [FiniteDimensional ℝ D]

/-- At a branch point the joint derivative still identifies the tangent
with the full kernel of the linearized equation. -/
def tangentEquiv (hp : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,B) ∞ p) (t : Cartesian p P.f) :
    (D × V) ≃ₗ[ℝ] tangentPullback (realD D B p t.val.1).toLinearMap
      (bundleD (B := B) (V := V) P.f t.val.2) := by
  let _ := atlas P p hp
  letI := manifold P p hp
  apply (smooth P p hp).tangent hp P.smooth t (submersion P t.val.2)
  simp only [Module.finrank_prod]
  omega

theorem tangentEquiv_val (t : Cartesian p P.f) (v : D × V) :
    letI := atlas P p hp
    (tangentEquiv P p hp t v).val =
      (realD (D × V) D («over» p P.f) t v, realD (D × V) (B × V) (forget p P.f) t v) := rfl

omit [FiniteDimensional ℝ D] in
theorem smooth_liftSection (u : M → X) (hu : ContMDiff IM IX ∞ u) :
    letI := atlas P (P.f ∘ u) (P.smooth.comp hu)
    ContMDiff IM IE ∞ (liftSection P.f u) := by
  let _ := atlas P (P.f ∘ u) (P.smooth.comp hu)
  exact ((smooth P (P.f ∘ u) (P.smooth.comp hu)).map_iff (liftSection P.f u)).mpr
    ⟨contMDiff_id,hu⟩

theorem tangent_liftSection (u : M → X) (hu : ContMDiff IM IX ∞ u) (m : M) (v : D) :
    letI := atlas P (P.f ∘ u) (P.smooth.comp hu)
    (tangentEquiv P (P.f ∘ u) (P.smooth.comp hu) (liftSection P.f u m)
      (realD D (D × V) (liftSection P.f u) m v)).val = (v,realD D (B × V) u m v) := by
  let _ := atlas P (P.f ∘ u) (P.smooth.comp hu)
  have hl := (smooth_liftSection P u hu m).mdifferentiableAt (by simp)
  have hs := smooth P (P.f ∘ u) (P.smooth.comp hu)
  have h₁ := realD_comp m ((hs.left _).mdifferentiableAt (by simp)) hl
  have h₂ := realD_comp m ((hs.right _).mdifferentiableAt (by simp)) hl
  have e : realD D D («over» (P.f ∘ u) P.f ∘ liftSection P.f u) m = ContinuousLinearMap.id ℝ D :=
    realD_id m
  exact Prod.ext (DFunLike.congr_fun (h₁.symm.trans e) v) (DFunLike.congr_fun h₂.symm v)

end NonlinearBKNMorphism.Subfibrations.Cartesian
