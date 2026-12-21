import NonlinearBKNMorphism.Geometry.Subfibrations.ParameterDerivative
import NonlinearBKNMorphism.Geometry.Subfibrations.ParameterBracket
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianFrameBracket
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianPreservation

/-!
# Parallelism and equivariance with smoothly varying generators
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.Cartesian
open NonlinearBKNMorphism.Sections NonlinearBKNMorphism.Graphs.Hamiltonian
open NonlinearBKNMorphism.Graphs.ComplexCoordinates
open Filter
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open ComplexFiberBundle.Geometry.ComplexBundles

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  (P : ComplexFiberBundleOver B V X S Y)


universe a

variable {D : Type u} {M : Type a} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [FiniteDimensional ℂ D] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace D M] [IsManifold 𝓘(ℂ,D) 1 M]
  (p : M → S) (hp : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,B) ∞ p)

local notation "E" => D × V
local instance pvLawModelRank : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D
local instance pvLawModelReal : IsManifold 𝓘(ℝ,D) ∞ M := Graphs.realBaseSmooth D M

local instance pvLawSourceRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance pvLawSourceReal : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

local notation "C" => Cartesian p P.f
local notation "π₁" => «over» p P.f
local notation "π₂" => forget p P.f
local notation "Q" => bundle P p hp
local notation "IM" => 𝓘(ℝ,D)
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IE" => 𝓘(ℝ,D × V)
local notation "IS" => 𝓘(ℝ,B)

open Coupling Coupling.Global
open NzLean.RelativelyKahlerFibrations.Definition42

set_option maxHeartbeats 1300000


open Graphs VectorField GeometricData

variable (m : FiberComoment B V P.f) (H : RealConnection B V P.f)
    {g : FiberwiseKahlerMetric P}
local notation "μ" => comoment P p m hp
local notation "L" => connection P p hp H
local notation "g₁" => metric P p hp g

theorem parallel_smooth_family (h : RelativeLaw g m) (hp₀ : m.Parallel H)
    (hμ : SmoothComoment P m D M)
    (gen : ParameterFrames P p hp m) :
    letI := atlas P p hp
    letI := manifold P p hp
    (μ).Parallel L := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  intro r a A ha t ht
  let y := t.val.1
  let s := p y
  have hs : p y ∈ (chartAt B s).source := mem_chart_source _ _
  have hx : P.f t.val.2 ∈ (chartAt B s).source := by rw [← t.property]; exact hs
  obtain ⟨d⟩ := gen r A ha y ht
  let u := movedAxis (B := B) p r s a
  let G := axisFamily P H s
  let U := horizontalAxis L r a
  have hv (z : C) (_ : π₁ z ∈ (chartAt D r).source) :
      realD E D π₁ z (U z) = baseAxis r a (π₁ z) := (L).right _ _
  have hu : ∀ᶠ z in 𝓝 y, ∀ w : C, π₁ w = z → realD E (B × V) π₂ w (U w) = G w.val.2 (u z) := by
    filter_upwards [(hp y).continuousAt.eventually ((chartAt B s).open_source.eventually_mem hs)]
      with z hz
    intro w hw
    subst z
    exact axis_forget P p hp H (t := w) hz a
  have hm := movedAxis_smooth p hp (r := r) (s := s) (y := y) ht hs a
  obtain ⟨hv',he⟩ := d.bracket U (fun _ => G) u r a ht hm
    (fun x h b => horizontal_smooth (P := P) (K := H) (r := s) (x := x)
      (by rw [h]; exact hs) b)
    (fun z hz b => (horizontal_smooth (P := P) (K := H) (r := s) (x := π₂ z)
      (by change P.f z.val.2 ∈ _; rw [← z.property]; change z.val.1 = y at hz; rw [hz]; exact hs) b).comp z
        ((smooth P p hp).right z)) (fun _ _ => rfl) ha
    (fun z hz => horizontal_smooth (P := Q) (K := L) (r := r) (x := z)
      (by change π₁ z ∈ _; rw [hz]; exact ht) a)
    hu hv
  let w := realD D (ℝ × D) d.coeff y (baseAxis r a y)
  let Z := fun x => d.family y x w
  let V₀ := fun x => d.family y x (d.coeff y)
  let T := mlieBracket IX (horizontalAxis H s (u y)) V₀
  have hm₁ : FiberComoment.along P.f Z (P.f t.val.2) ∈ m.space (P.f t.val.2) :=
    (d.admissible y w t.val.2 hx).2
  have hd := hp₀ s (u y) V₀ (d.admissible y (d.coeff y)) t.val.2 hx
  have hm₂ : FiberComoment.along P.f T (P.f t.val.2) ∈ m.space (P.f t.val.2) := hd.1
  have hm₃ : FiberComoment.along P.f (fun x => Z x + T x) (P.f t.val.2) ∈ m.space (P.f t.val.2) :=
    (m.space (P.f t.val.2)).add_mem hm₁ hm₂
  obtain ⟨k,e⟩ := transport_value (P := P) (p := p) (hp := hp) (m := m)
    t _ hm₃ (mlieBracket IE U A) hv' he
  refine ⟨k,?_⟩
  have ev := (d.differential t rfl h hμ r ha ht).2 (U t)
  have hf : realD E (B × V) π₂ t (U t) = horizontalAxis H s (u y) t.val.2 :=
    axis_forget P p hp H (t := t) hs a
  erw [hv t ht,hf,hd.2] at ev
  refine ev.trans (Eq.trans ?_ e.symm)
  change m.value Z t.val.2 + m.value T t.val.2 = m.value (fun x => Z x + T x) t.val.2
  rw [FiberComoment.value_eq _ _ hm₁,FiberComoment.value_eq _ _ hm₂,
    FiberComoment.value_eq _ _ hm₃]
  exact (map_add (m.μ t.val.2) ⟨_,hm₁⟩ ⟨_,hm₂⟩).symm

theorem equivariant_smooth_family (h : FiberEquivariant P g H m)
    (gen : ParameterFrames P p hp m) :
    letI := atlas P p hp
    letI := manifold P p hp
    FiberEquivariant Q g₁ L μ := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  intro r U A hu ha t ht
  let y := t.val.1
  let s := p y
  have hx : P.f t.val.2 ∈ (chartAt B s).source := by rw [← t.property]; exact mem_chart_source _ _
  obtain ⟨d⟩ := gen r A ha y ht
  obtain ⟨e⟩ := gen r U hu y ht
  have hv (z : C) (hz : π₁ z ∈ (chartAt D r).source) :
      realD E D π₁ z (U z) = baseAxis r 0 (π₁ z) := by
    rw [baseAxis,map_zero]
    exact (μ).vertical _ _ (hu z hz).2 ⟨z,rfl⟩
  obtain ⟨hv',he⟩ := d.bracket U e.family e.coeff r 0 ht e.smooth
    (fun x h b => (e.admissible y b x (by rw [h]; exact mem_chart_source _ _)).1)
    (fun z hz c => by
      have h₀ := e.regular c (π₂ z) ((z.property.symm).trans (congrArg p hz))
      rw [show (y,π₂ z) = (π₁ z,π₂ z) from Prod.ext hz.symm rfl] at h₀
      exact h₀.comp
        (f := fun w : C => (π₁ w,π₂ w)) z
        (((smooth P p hp).left z).prodMk ((smooth P p hp).right z)))
    e.fixed ha (fun z hz => (hu z (by change π₁ z ∈ _; rw [hz]; exact ht)).1) e.read hv
  let Z := fun x => e.family y x (e.coeff y)
  let V₀ := fun x => d.family y x (d.coeff y)
  let T := mlieBracket IX Z V₀
  have hd := h s Z V₀ (e.admissible y _) (d.admissible y _) t.val.2 hx
  have eq : pushField P p hp y rfl (FiberComoment.along π₁ (mlieBracket IE U A) y) =
      FiberComoment.along P.f T (p y) := by
    refine he.trans ?_
    funext x
    simp only [FiberComoment.along,baseAxis,map_zero,zero_add]
    rfl
  obtain ⟨k,l⟩ := transport_value (P := P) (p := p) (hp := hp) (m := m)
    t _ hd.1 (mlieBracket IE U A) hv' eq
  refine ⟨k,l.trans (hd.2.trans ?_)⟩
  have hc := connection_two P p hp g H g₁ (metric_apply P p hp g)
  erw [hc,val_pull]
  exact congrArg₂ (fun u v => val (connectionTwo g H) t.val.2 ![u,v])
    (e.read.self_of_nhds t rfl).symm (d.read.self_of_nhds t rfl).symm

end NonlinearBKNMorphism.Subfibrations.Cartesian
