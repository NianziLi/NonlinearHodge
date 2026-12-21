import NonlinearBKNMorphism.Geometry.Subfibrations.ParameterFrame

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
local instance pfjetModelRank : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D
local instance pfjetModelReal : IsManifold 𝓘(ℝ,D) ∞ M := Graphs.realBaseSmooth D M

local instance pfjetSourceRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance pfjetSourceReal : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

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
variable (m : FiberComoment B V P.f)
local notation "μ" => comoment P p m hp


local notation "J" => ℝ × D
local notation "IR" => 𝓘(ℝ,ℝ)

namespace ParameterFrame
variable {P p m hp} {y : M} {A : Cartesian p P.f → D × V} (d : ParameterFrame P p m hp y A)

omit [T2Space M] [SecondCountableTopology M] in
theorem differential (t : C) (ht : π₁ t = y)
    {g : FiberwiseKahlerMetric P} (h : RelativeLaw g m)
    (hμ : SmoothComoment P m D M) :
    letI := atlas P p hp
    letI := manifold P p hp
    ∀ r, (μ).Admissible A r → y ∈ (chartAt D r).source →
    ContMDiffAt IE IR ∞ ((μ).value A) t ∧ ∀ v : E,
    Global.D E ℝ ((μ).value A) t v =
      m.value (fun x => d.family y x (realD D J d.coeff y (realD E D π₁ t v))) t.val.2 +
      Global.D (B × V) ℝ (m.value (fun x => d.family y x (d.coeff y))) t.val.2
        (realD E (B × V) π₂ t v) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  intro r ha hr
  subst y
  let q := Cartesian.smooth P p hp
  let K := fun z : C => d.potential (π₁ z) (π₂ z)
  let b := d.coeff ∘ π₁
  have hx : P.f (π₂ t) ∈ (chartAt B (p (π₁ t))).source := by
    change P.f t.val.2 ∈ _
    rw [← t.property]
    exact mem_chart_source _ _
  have hx' : P.f (π₂ t) = p (π₁ t) := t.property.symm
  have ep (w : J) : (fun z => K z w) =ᶠ[𝓝 t]
      fun z => m.value (fun x => d.family (π₁ z) x w) (π₂ z) := by
    filter_upwards [((P.smooth.comp q.right) t).continuousAt.eventually
      ((chartAt B (p (π₁ t))).open_source.eventually_mem hx)] with z hz
    exact d.potential_eq _ _ hz w
  have hs (w : J) := (h _ _ (d.admissible (π₁ t) w) _ hx).1
  have e₀ : (fun z => K z (b t)) =ᶠ[𝓝 t]
      (m.value (fun x => d.family (π₁ t) x (b t))) ∘ π₂ := by
    filter_upwards [ep (b t)] with z hz
    refine hz.trans ?_
    exact congrArg (fun U => m.value U (π₂ z)) (funext (fun x => d.fixed (π₁ z) x))
  have hk (w : J) : ContMDiffAt IE IR ∞ (fun z => K z w) t := by
    have h' := hμ (p (π₁ t)) (π₁ t) (fun z x => d.family z x w) (fun z => d.admissible z w)
      (d.regular w) _ hx'
    exact (h'.comp (f := fun z : C => (π₁ z,π₂ z)) t
      ((q.left t).prodMk (q.right t))).congr_of_eventuallyEq (ep w)
  have hb : ContMDiffAt IE 𝓘(ℝ,J) ∞ b t := d.smooth.comp t (q.left t)
  have he := d.value_at t rfl r ha hr
  constructor
  · have h' : ContMDiffAt IE 𝓘(ℝ,J →L[ℝ] ℝ) ∞ K t := by
      rw [contMDiffAt_iff_source,contMDiffWithinAt_iff_contDiffWithinAt,
        contDiffWithinAt_clm_apply]
      intro w
      exact contMDiffWithinAt_iff_contDiffWithinAt.mp (contMDiffAt_iff_source.mp (hk w))
    exact (h'.clm_apply hb).congr_of_eventuallyEq he
  intro v
  have hd : Global.D E J b t v = realD D J d.coeff (π₁ t) (realD E D π₁ t v) :=
    DFunLike.congr_fun (mfderiv_comp t (d.smooth.mdifferentiableAt (by simp))
      ((q.left t).mdifferentiableAt (by simp))) v
  refine (DFunLike.congr_fun (he.mfderiv_eq (I := IE) (I' := IR)) v).trans ?_
  refine (varying_pair (A := K) hk hb v).trans ?_
  rw [hd]
  refine congrArg₂ (· + ·) (d.potential_eq _ _ hx _) ?_
  exact (DFunLike.congr_fun (e₀.mfderiv_eq (I := IE) (I' := IR)) v).trans
    (DFunLike.congr_fun (mfderiv_comp t ((hs (b t)).mdifferentiableAt (by simp))
      ((q.right t).mdifferentiableAt (by simp))) v)

end ParameterFrame
theorem vertical_smooth_family {g : FiberwiseKahlerMetric P} (h : RelativeLaw g m)
    (hμ : SmoothComoment P m D M) (gen : ParameterFrames P p hp m) :
    letI := atlas P p hp
    letI := manifold P p hp
    RelativeLaw (P := Q) (metric P p hp g) μ := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  intro r A ha t ht
  obtain ⟨d⟩ := gen r A ha t.val.1 ht
  obtain ⟨h₁,h₂⟩ := d.differential t rfl h hμ r ha ht
  refine ⟨h₁,fun v => ?_⟩
  have hx : P.f t.val.2 ∈ (chartAt B (p t.val.1)).source := by
    rw [← t.property]
    exact mem_chart_source _ _
  have ev : realD E D π₁ t v.val = 0 := v.property
  have hv := h₂ v.val
  erw [ev,map_zero] at hv
  have hz : m.value (fun x => d.family t.val.1 x 0) t.val.2 = 0 := by
    rw [← d.potential_eq _ _ hx,map_zero]
  rw [hz,zero_add] at hv
  refine hv.trans ?_
  have hl := (h _ _ (d.admissible t.val.1 (d.coeff t.val.1)) t.val.2 hx).2 (fiberEquiv P p hp t v)
  refine hl.trans ?_
  refine congrArg Neg.neg (congrArg (fun a => g.omegaRel.form t.val.2 a
    (fiberEquiv P p hp t v)) (Subtype.ext ?_))
  exact (d.read.self_of_nhds t rfl).symm

end NonlinearBKNMorphism.Subfibrations.Cartesian
