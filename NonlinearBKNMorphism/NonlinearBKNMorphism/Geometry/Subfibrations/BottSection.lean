import NonlinearBKNMorphism.Geometry.Subfibrations.BottStability
import NonlinearBKNMorphism.Geometry.Subfibrations.GlobalDolbeault

/-!
The same coefficient represents a tangent germ in the ambient real
coordinates and in the fiber coordinates of an adapted product chart.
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

namespace NonlinearBKNMorphism.Subfibrations

open Linearization Linearization.Curved Graphs
open NzLean.ComplexGeometry.AssociatedBundle

set_option maxHeartbeats 900000

universe u v w z t d
variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}

local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)

variable {E : Type d} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    {T : Type t} [TopologicalSpace T] [ChartedSpace E T]
    {D : QuotientDbar P}

local notation "IE" => 𝓘(ℝ,E)

namespace ImmersedFamily

variable {F : ImmersedFamily (dolbeaultJ P D) E T}
    {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]
    [IsScalarTower ℝ ℂ G]

variable {R : Type u} [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedSpace ℂ R]
    [IsScalarTower ℝ ℂ R]

local notation "IR" => 𝓘(ℝ,R)



open Bott
local notation "L" => B × V
local notation "ii" => Complex.I

namespace FamilyChart
variable (a : F.FamilyChart R) (C : ProductChart P G) {y : R}

local notation "x₀" => a.c.symm y
local notation "o₀" => F.u (a.c.symm y)


theorem read_push (hy : y ∈ a.domain C) (v : R) (hv : a.p v = 0) :
    C.frame hy.2 (F.vertical10 x₀ ⟨a.back y v,(a.vertical hy.1 v).mpr hv⟩) =
      fderiv ℝ (a.fiber C) y v := by
  rw [C.frame_read]
  exact (C.coordinate_graph hy.2 ⟨F.du x₀ (a.back y v),
      (F.project x₀ _).trans ((a.vertical hy.1 v).mpr hv)⟩).trans (a.fiber_deriv C hy v).symm

theorem moving [FiniteDimensional ℝ R] (hy : y ∈ a.domain C) {Z : ∀ t, P.T10 (F.u t)}
    (hd : MDifferentiableAt IE IX (F.realPart o₀ Z) x₀)
    (ht : ∀ᶠ t in 𝓝 x₀, Z t ∈ F.tangent10 t) :
    ∃ b : R → R, DifferentiableAt ℝ b y ∧ (∀ᶠ q in 𝓝 y, a.p (b q) = 0) ∧
      pushed (a.ambient o₀) b =ᶠ[𝓝 y] F.realPart o₀ Z ∘ a.c.symm ∧
      pushed (a.ambient o₀) (imag b) =ᶠ[𝓝 y] F.imagPart o₀ Z ∘ a.c.symm ∧
      pushed (a.fiber C) b =ᶠ[𝓝 y] a.readSection C Z := by
  let _ : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
  let U := a.ambient o₀
  have h : y ∈ a.window o₀ := ⟨hy.1,mem_chart_source L o₀⟩
  have hn := (a.open_window o₀).eventually_mem h
  have hz : DifferentiableAt ℝ (F.realPart o₀ Z ∘ a.c.symm) y :=
    mdifferentiableAt_iff_differentiableAt.mp
      (hd.comp y ((a.inv hy.1).mdifferentiableAt (by simp)))
  have hg : ∀ᶠ q in 𝓝 y, ∃ v, a.p v = 0 ∧
      fderiv ℝ U q v = (F.realPart o₀ Z ∘ a.c.symm) q ∧
      fderiv ℝ U q (-(ii • v)) = (F.imagPart o₀ Z ∘ a.c.symm) q := by
    filter_upwards [hn,(a.inv hy.1).continuousAt.eventually ht] with q hq ht'
    exact a.ambient_tangent o₀ hq Z ht'
  have hu := ((a.ambient_smooth o₀ h).fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  obtain ⟨b,hb,he⟩ := moving_coefficients hu (a.ambient_inj o₀ h) hz
    (hg.mono fun _ hq => by obtain ⟨v,_,hv,_⟩ := hq; exact ⟨v,hv⟩)
  have hk : ∀ᶠ q in 𝓝 y, a.p (b q) = 0 ∧ pushed U (imag b) q =
      (F.imagPart o₀ Z ∘ a.c.symm) q := by
    filter_upwards [hn,hg,he] with q hq h₁ h₂
    obtain ⟨v,hv,hr,hi⟩ := h₁
    obtain rfl := a.ambient_inj o₀ hq (hr.trans h₂.symm)
    exact ⟨hv,hi⟩
  refine ⟨b,hb,hk.mono fun _ h => h.1,he,hk.mono fun _ h => h.2,?_⟩
  filter_upwards [hn,(a.open_domain C).eventually_mem hy,hk,he] with q hq hc hv he'
  let m : (F.π (a.c.symm q)).ker := ⟨a.back q (b q),(a.vertical hc.1 _).mpr hv.1⟩
  have he'' : F.vertical10 (a.c.symm q) m = Z (a.c.symm q) := by
    apply F.rep_injective
    have hj : Function.Injective (read B V o₀ (F.u (a.c.symm q))) :=
      Function.LeftInverse.injective (ret_read B V _ _ hq.2)
    exact hj ((a.ambient_deriv o₀ hq (b q)).symm.trans he')
  have e : C.frame hc.2 (F.vertical10 (a.c.symm q) m) = fderiv ℝ (a.fiber C) q (b q) :=
    a.read_push C hc _ hv.1
  rw [he'',C.frame_read] at e
  exact e.symm

end FamilyChart
end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
