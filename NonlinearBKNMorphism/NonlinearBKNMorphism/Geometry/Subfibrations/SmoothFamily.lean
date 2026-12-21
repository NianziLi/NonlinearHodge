import NonlinearBKNMorphism.Geometry.Subfibrations.ComplexFamily

/-!
The smooth tangent flag of an immersed family, without integrability or
holomorphicity of the total lift. The relative tangent is complex because
the differential intertwines the two structures on the vertical kernel.
-/

noncomputable section
open Filter Set
open scoped Manifold ContDiff Topology
namespace NonlinearBKNMorphism.Subfibrations.Adapted
open Graphs.ComplexCoordinates

variable {D G X Y : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [TopologicalSpace X] [ChartedSpace D X] [IsManifold 𝓘(ℝ,D) ∞ X]
  [TopologicalSpace Y] [ChartedSpace G Y] [IsManifold 𝓘(ℝ,G) ∞ Y]

theorem real_chart (i x : X) (hx : x ∈ (chartAt D i).source) :
    Function.LeftInverse (realD D D (chartAt D i).symm (chartAt D i x))
      (realD D D (chartAt D i) x) ∧
    Function.LeftInverse (realD D D (chartAt D i) x)
      (realD D D (chartAt D i).symm (chartAt D i x)) := by
  let c := chartAt D i
  have h₁ : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,D) c x :=
    (contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hx)).mdifferentiableAt (show (∞ : ℕ∞ω) ≠ 0 by simp)
  have h₂ : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,D) c.symm (c x) :=
    (contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds
      (c.map_source hx))).mdifferentiableAt (show (∞ : ℕ∞ω) ≠ 0 by simp)
  refine ⟨realD_left_inv c hx h₁ h₂,?_⟩
  have h := realD_left_inv c.symm (c.map_source hx) h₂ (by
    rw [c.left_inv hx]
    exact h₁)
  rw [c.left_inv hx] at h
  exact h

theorem real_change (i : X) (j : Y) {f : X → Y} (hf : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,G) ∞ f)
    (x : X) (hi : x ∈ (chartAt D i).source) (hj : f x ∈ (chartAt G j).source) :
    ContDiffAt ℝ ∞ (chartAt G j ∘ f ∘ (chartAt D i).symm) (chartAt D i x) ∧
    ∀ v, fderiv ℝ (chartAt G j ∘ f ∘ (chartAt D i).symm) (chartAt D i x) v =
      realD G G (chartAt G j) (f x)
        (realD D G f x (realD D D (chartAt D i).symm (chartAt D i x) v)) := by
  let c := chartAt D i
  let e := chartAt G j
  have h₁ : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ c.symm (c x) :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (c.map_source hi))
  have h₂ : ContMDiffAt 𝓘(ℝ,G) 𝓘(ℝ,G) ∞ e (f (c.symm (c x))) :=
    contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds (by rwa [c.left_inv hi]))
  refine ⟨contMDiffAt_iff_contDiffAt.mp (h₂.comp (c x) ((hf _).comp (c x) h₁)),?_⟩
  intro v
  have h₃ := h₁.mdifferentiableAt (show (∞ : ℕ∞ω) ≠ 0 by simp)
  have h₄ := h₂.mdifferentiableAt (show (∞ : ℕ∞ω) ≠ 0 by simp)
  have h₅ := hf.mdifferentiable (by simp)
  rw [← realD_model,realD_comp (c x) (f := f ∘ c.symm) h₄ ((h₅ _).comp _ h₃),
    realD_comp (c x) (h₅ _) h₃]
  simp only [ContinuousLinearMap.comp_apply,Function.comp_apply,c.left_inv hi]
  rfl

end NonlinearBKNMorphism.Subfibrations.Adapted
end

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

omit [IsScalarTower ℝ ℂ D] in
theorem inFiber_complex (x : T) (v : A) (hv : F.InFiber x v) :
    F.InFiber x (I.J (F.u x) v) := by
  obtain ⟨w,hw,rfl⟩ := hv
  exact ⟨Complex.I • w,by rw [map_smul,hw,smul_zero],F.hol x w hw⟩

/-- The canonical real image subspace of the vertical differential. -/
def tangentImage (x : T) : Submodule ℝ (A) :=
  ((F.π x).ker.restrictScalars ℝ).map (F.du x)

theorem tangentImage_iff (x : T) (v : A) : v ∈ F.tangentImage x ↔ F.InFiber x v := Iff.rfl

variable [FiniteDimensional ℂ D]

omit [IsScalarTower ℝ ℂ D] in
theorem vertical_rank (x : T) :
    Module.finrank ℂ (F.π x).ker = Module.finrank ℂ D - Module.finrank ℂ B := by
  have h := (F.π x).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (F.onto x),finrank_top] at h
  omega

theorem tangent_rank (x : T) :
    Module.finrank ℝ (F.tangentImage x) = 2 * (Module.finrank ℂ D - Module.finrank ℂ B) := by
  have h := Module.finrank_mul_finrank ℝ ℂ (F.π x).ker
  rw [Complex.finrank_real_complex,F.vertical_rank] at h
  unfold tangentImage
  exact (Submodule.equivMapOfInjective (F.du x) (F.injective x)
    ((F.π x).ker.restrictScalars ℝ)).finrank_eq.symm.trans h.symm

variable [IsManifold 𝓘(ℂ,D) 1 T]

set_option maxHeartbeats 850000 in
/-- Smooth matrix data on preferred real charts. -/
def smoothData : Data ℝ D B D (A) F.AlongVertical F.InFiber := by
  let _ := Graphs.realBaseSmooth D T
  let _ := Graphs.realBaseSmooth B S
  let a (i : T) := chartAt D i
  let e (i : T) := chartAt (A) (F.u i)
  let b (i : T) := chartAt B (P.f (F.u i))
  let U (i : T) := (a i).source ∩ F.u ⁻¹' (e i).source ∩
    (P.f ∘ F.u) ⁻¹' (b i).source
  have hU (i : T) : U i ∈ 𝓝 i :=
    inter_mem (inter_mem ((a i).open_source.mem_nhds (mem_chart_source _ _))
      (F.smooth.continuous.continuousAt.preimage_mem_nhds
        ((e i).open_source.mem_nhds (mem_chart_source _ _))))
      ((P.smooth.continuous.comp F.smooth.continuous).continuousAt.preimage_mem_nhds
        ((b i).open_source.mem_nhds (mem_chart_source _ _)))
  let f (i x : T) := (realD A A (e i) (F.u x)).toLinearMap
  let r (i x : T) := (realD A A (e i).symm ((e i) (F.u x))).toLinearMap
  let d (i x : T) := fderiv ℝ (e i ∘ F.u ∘ (a i).symm) (a i x)
  let p (i x : T) := fderiv ℝ (b i ∘ P.f ∘ (e i).symm) ((e i) (F.u x))
  let L (i j x : T) := fderiv ℝ (e j ∘ (id : X → X) ∘ (e i).symm) ((e i) (F.u x))
  have hs (i x : T) (hx : x ∈ U i) :
      ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,A) ∞ (e i ∘ F.u) x :=
    (contMDiffOn_chart.contMDiffAt ((e i).open_source.mem_nhds hx.1.2)).comp x (F.smooth x)
  have hId : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,A) ∞ (id : X → X) := contMDiff_id
  refine assemble (fun x => F.du x) (fun x => realD A B P.f (F.u x)) F.AlongVertical
    F.InFiber (fun _ _ => Iff.rfl) F.inFiber_transverse F.injective F.transverse U hU f r
    (fun i _ hx => (real_chart (F.u i) _ hx.1.2).1)
    (fun i _ hx => (real_chart (F.u i) _ hx.1.2).2) d p ?_ ?_ ?_ L ?_ ?_
  · intro i x hx
    have hs' := (real_change i (F.u i) F.smooth x hx.1.1 hx.1.2).1
    exact (hs'.fderiv_right (m := ∞) (by simp)).comp_contMDiffAt
      (contMDiffOn_chart.contMDiffAt ((a i).open_source.mem_nhds hx.1.1))
  · intro i x hx
    have hs' := (real_change (F.u i) (P.f (F.u i)) P.smooth _ hx.1.2 hx.2).1
    exact ContDiffAt.comp_contMDiffAt (f := e i ∘ F.u) (x := x)
      (hs'.fderiv_right (m := ∞) (by simp)) (hs i x hx)
  · intro i x hx
    obtain ⟨ha,hb⟩ := real_chart i x hx.1.1
    obtain ⟨hc,hd⟩ := real_chart (P.f (F.u i)) (P.f (F.u x)) hx.2
    refine ⟨⟨_,⟨hb.injective,ha.surjective⟩,
      (real_change i (F.u i) F.smooth x hx.1.1 hx.1.2).2⟩,
      ⟨_,⟨hc.injective,hd.surjective⟩,map_zero _,?_⟩⟩
    intro v
    have h := (real_change (F.u i) (P.f (F.u i)) P.smooth _ hx.1.2 hx.2).2 (f i x v)
    exact h.trans (congrArg (fun w => realD B B (b i) (P.f (F.u x))
      (realD A B P.f (F.u x) w)) ((real_chart (F.u i) _ hx.1.2).1 v))
  · intro i j x hx hy v
    have h := (real_change (F.u i) (F.u j) hId (F.u x) hx.1.2 hy.1.2).2 v
    rw [realD_id] at h
    exact h
  · intro i j x hx hy
    have hs' := (real_change (F.u i) (F.u j) hId (F.u x) hx.1.2 hy.1.2).1
    exact ContDiffAt.comp_contMDiffAt (f := e i ∘ F.u) (x := x)
      (hs'.fderiv_right (m := ∞) (by simp)) (hs i x hx)

theorem smooth_atlas :
    Nonempty (FlagAtlas ℝ D B (RankModel ℝ (Module.finrank ℝ D - Module.finrank ℝ B))
      (RankModel ℝ (Module.finrank ℝ (A) - Module.finrank ℝ D)) F.AlongVertical F.InFiber) := by
  let _ : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D
  let _ : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
  exact F.smoothData.glue

end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
