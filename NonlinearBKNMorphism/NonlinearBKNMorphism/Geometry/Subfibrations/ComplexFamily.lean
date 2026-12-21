import NonlinearBKNMorphism.Geometry.Subfibrations.HolomorphicFrames
import NonlinearBKNMorphism.Geometry.Subfibrations.AdaptedImmersion
import NonlinearBKNMorphism.Geometry.Correspondence.SubfibrationGeometry

/-!
Global holomorphic tangent and normal coordinates for an immersed family.
Integrability is expressed by an ambient chart cover intertwining the given
total complex structure. The source keeps its prescribed complex manifold.
-/

noncomputable section
open Filter Set NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open scoped Manifold ContDiff Topology

namespace NonlinearBKNMorphism.Subfibrations

open Graphs Graphs.ComplexCoordinates Adapted

universe u v w z d t

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {P : ComplexFiberBundleOver B V X S Y}
    {D : Type d} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedSpace ℂ D]
    [IsScalarTower ℝ ℂ D] {T : Type t} [TopologicalSpace T] [ChartedSpace D T]
    {I : TotalJ P}

namespace ImmersedFamily
variable (F : ImmersedFamily I D T)
local notation "A" => B × V

/-- The ambient vertical tangent subspace pulled back along the immersion. -/
def AlongVertical (x : T) (v : A) : Prop := realD A B P.f (F.u x) v = 0

omit [IsScalarTower ℝ ℂ D] in
theorem inFiber_transverse (x : T) (v : A) :
    F.InFiber x v ↔ ∃ w, realD A B P.f (F.u x) (F.du x w) = 0 ∧ F.du x w = v := by
  exact exists_congr fun w => and_congr_left' (Iff.of_eq (congrArg (· = 0) (F.project x w).symm))

omit [IsScalarTower ℝ ℂ D] in
theorem transverse (x : T) : Function.Surjective ((realD A B P.f (F.u x)) ∘ F.du x) := by
  intro b
  obtain ⟨w,hw⟩ := F.onto x b
  exact ⟨w,(F.project x w).trans hw⟩

variable [FiniteDimensional ℂ D] [IsManifold 𝓘(ℂ,D) 1 T]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]
    [IsScalarTower ℝ ℂ G] [FiniteDimensional ℂ G]

omit [IsScalarTower ℝ ℂ G] [FiniteDimensional ℂ G] in
private theorem chart_right {x : X} (e : Chart I.endomorphism G)
    (he : x ∈ e.e.source) :
    Function.LeftInverse (realD A G e.e x) (realD G A e.e.symm (e.e x)) := by
  have h := e.right (e.e.map_source he)
  rwa [e.e.left_inv he] at h

private theorem preferred_bijective {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℂ,E) 1 Z]
    (i x : Z) (h : x ∈ (chartAt E i).source) :
    Function.Bijective (realD E E (chartAt E i) x) ∧
    Function.Bijective (realD E E (chartAt E i).symm (chartAt E i x)) := by
  let a := preferred E i
  have hl := a.left h
  have hr := a.right (a.e.map_source h)
  rw [a.e.left_inv h] at hr
  exact ⟨⟨hl.injective,hr.surjective⟩,⟨hr.injective,hl.surjective⟩⟩

set_option maxHeartbeats 800000 in
/-- Differential data in the actual source, ambient and base charts. -/
def complexData (C : Cover I.endomorphism G)
    (hu : ∀ x v, F.du x (Complex.I • v) = I.J (F.u x) (F.du x v)) :
    Data ℂ D B D G F.AlongVertical F.InFiber := by
  let a (i : T) := preferred D i
  let e (i : T) := C.atPoint (F.u i)
  let b (i : T) := preferred B (P.f (F.u i))
  let U (i : T) := (a i).e.source ∩ F.u ⁻¹' (e i).e.source ∩
    (P.f ∘ F.u) ⁻¹' (b i).e.source
  have hU (i : T) : U i ∈ 𝓝 i :=
    inter_mem (inter_mem ((a i).e.open_source.mem_nhds (mem_chart_source _ _))
      (F.smooth.continuous.continuousAt.preimage_mem_nhds
        ((e i).e.open_source.mem_nhds (C.mem _))))
      ((P.smooth.continuous.comp F.smooth.continuous).continuousAt.preimage_mem_nhds
        ((b i).e.open_source.mem_nhds (mem_chart_source _ _)))
  let f (i x : T) := (realD A G (e i).e (F.u x)).toLinearMap
  let r (i x : T) := (realD G A (e i).e.symm ((e i).e (F.u x))).toLinearMap
  let d (i x : T) := fderiv ℂ ((e i).e ∘ F.u ∘ (a i).e.symm) ((a i).e x)
  let p (i x : T) := fderiv ℂ ((b i).e ∘ P.f ∘ (e i).e.symm) ((e i).e (F.u x))
  let L (i j x : T) := fderiv ℂ ((e j).e ∘ (id : X → X) ∘ (e i).e.symm) ((e i).e (F.u x))
  have hd : MDifferentiable 𝓘(ℝ,D) 𝓘(ℝ,A) F.u := F.smooth.mdifferentiable (by simp)
  have hp : MDifferentiable 𝓘(ℝ,A) 𝓘(ℝ,B) P.f := P.smooth.mdifferentiable (by simp)
  have hs (i x : T) (hx : x ∈ U i) :
      ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,G) ∞ ((e i).e ∘ F.u) x :=
    chart_map (J := standardJ D T) (e i) hd hu rfl hx.1.2
  have hId (x : X) (v : A) : realD A A id x (I.endomorphism x v) =
      I.endomorphism (id x) (realD A A id x v) := by simp
  refine assemble (fun x => F.du x) (fun x => realD A B P.f (F.u x)) F.AlongVertical
    F.InFiber (fun _ _ => Iff.rfl) F.inFiber_transverse F.injective F.transverse U hU f r
    (fun i _ hx => (e i).left hx.1.2) (fun i _ hx => chart_right (e i) hx.1.2)
    d p ?_ ?_ ?_ L ?_ ?_
  · intro i x hx
    have hs' := chart_smooth (a i) (e i) hd hu hx.1.1 hx.1.2
    exact (hs'.fderiv_right (m := ∞) (by simp)).comp_contMDiffAt
      (preferred_smooth i x hx.1.1)
  · intro i x hx
    have hs' := chart_smooth (e i) (b i) hp I.base hx.1.2 hx.2
    exact ContDiffAt.comp_contMDiffAt (f := (e i).e ∘ F.u) (x := x)
      (hs'.fderiv_right (m := ∞) (by simp)) (hs i x hx)
  · intro i x hx
    refine ⟨⟨_,(preferred_bijective (E := D) i x hx.1.1).2,?_⟩,
      ⟨_,(preferred_bijective (E := B) (P.f (F.u i)) (P.f (F.u x)) hx.2).1,map_zero _,?_⟩⟩
    · exact chart_deriv (a i) (e i) hd hu hx.1.1 hx.1.2
    · intro v
      have h := chart_deriv (e i) (b i) hp I.base hx.1.2 hx.2 (f i x v)
      exact h.trans (congrArg (fun w => realD B B (b i).e (P.f (F.u x))
        (realD A B P.f (F.u x) w)) ((e i).left hx.1.2 v))
  · intro i j x hx hy v
    have h := chart_deriv (e i) (e j) mdifferentiable_id hId hx.1.2 hy.1.2 v
    rw [realD_id] at h
    exact h
  · intro i j x hx hy
    have hs' := chart_smooth (e i) (e j) mdifferentiable_id hId hx.1.2 hy.1.2
    exact ContDiffAt.comp_contMDiffAt (f := (e i).e ∘ F.u) (x := x)
      (hs'.fderiv_right (m := ∞) (by simp)) (hs i x hx)

/-- The fixed middle and last factors are respectively the tangent and
normal models. Their dimensions are the relative dimension and codimension. -/
theorem holomorphic_atlas (C : Cover I.endomorphism G)
    (hu : ∀ x v, F.du x (Complex.I • v) = I.J (F.u x) (F.du x v)) :
    Nonempty (FlagAtlas ℂ D B (RankModel ℂ (Module.finrank ℂ D - Module.finrank ℂ B))
      (RankModel ℂ (Module.finrank ℂ G - Module.finrank ℂ D)) F.AlongVertical F.InFiber) :=
  (F.complexData C hu).glue

end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
