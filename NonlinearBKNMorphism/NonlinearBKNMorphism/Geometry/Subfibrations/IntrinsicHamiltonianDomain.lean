import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianFullDomain

/-!
# Intrinsic criterion for the full Hamiltonian domain

One may test the comoment domain directly on smooth vector fields on
the typical fiber with its induced symplectic form. A differentiable
primitive of such a contraction is automatically smooth. Neither
connectedness nor finite volume is required for this equivalence.
-/

noncomputable section
namespace NonlinearBKNMorphism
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



namespace Graphs.Hamiltonian

open Coupling Coupling.Global Subfibrations Set
open NzLean.RelativelyKahlerFibrations.Definition42
open private extend_in_chart from NonlinearBKNMorphism.Geometry.Subfibrations.CartesianRepresentative

local instance intrinsicRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance intrinsicReal : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

local notation "E" => B × V
local notation "IV" => 𝓘(ℝ,V)
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IR" => 𝓘(ℝ,ℝ)

set_option maxHeartbeats 1300000

omit [T2Space Y] [SecondCountableTopology Y] in
/-- An exact contraction of a smooth form with a smooth field admits
a smooth primitive, even on a disconnected, noncompact manifold. -/
theorem smooth_contraction_primitive
    {Ω : Subfibrations.TwoForm V Y} (hs : SmoothTwo Ω)
    {Z : Y → V} (hZ : ContMDiff IV ((IV).prod IV) ∞
      (fun y => (⟨y,Z y⟩ : TangentBundle IV Y)))
    {f : Y → ℝ} (hf : MDifferentiable IV IR f)
    (he : ∀ y v, Global.D V ℝ f y v = -val Ω y ![Z y,v]) :
    ContMDiff IV IR ∞ f := by
  intro y
  let c := chartAt V y
  have hc : y ∈ c.source := mem_chart_source _ _
  have hi : ContMDiffOn IV IV ∞ c.symm c.target := contMDiffOn_chart_symm
  have hd : ContDiffOn ℝ ∞ (f ∘ c.symm) c.target := by
    have hi' (x : V) (hx : x ∈ c.target) : MDifferentiableAt IV IV c.symm x :=
      (hi.contMDiffAt (c.open_target.mem_nhds hx)).mdifferentiableAt (by simp)
    refine (contDiffOn_infty_iff_fderiv_of_isOpen c.open_target).mpr ⟨?_,?_⟩
    · intro x hx
      exact (mdifferentiableAt_iff_differentiableAt.mp
        ((hf _).comp x (hi' x hx))).differentiableWithinAt
    · apply (smooth_contraction_plot hs c.open_target hi (ξ := Z)
        (fun x _ => hZ _)).neg.congr
      intro x hx
      have h := mfderiv_comp x (hf _) (hi' x hx)
      rw [mfderiv_eq_fderiv] at h
      apply ContinuousLinearMap.ext
      intro v
      exact (DFunLike.congr_fun h v).trans (he _ _)
  have h₁ : ContMDiffAt IV IV ∞ c y :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hc)
  apply ((contMDiffAt_iff_contDiffAt.mpr (hd.contDiffAt
    (c.open_target.mem_nhds (c.map_source hc)))).comp y h₁).congr_of_eventuallyEq
  filter_upwards [c.open_source.eventually_mem hc] with x hx
  exact congrArg f (c.left_inv hx).symm

variable (g : FiberwiseKahlerMetric P) (H : RealConnection B V P.f)
    (m : FiberComoment B V P.f)

section Slice
variable (s : S)
local notation "F" => RealFiber.slice P g H s

/-- Include a vector field on the typical fiber into the ambient tangent bundle. -/
def include_fiber_field (Z : Y → V) (x : {x : X // P.f x = s}) : E :=
  Global.D V E (F).incl ((F).e.symm x) (Z ((F).e.symm x))

local notation "W" => include_fiber_field P g H s

theorem include_fiber_field_at (Z : Y → V) (y : Y) :
    (W) Z ((F).e y) = Global.D V E (F).incl y (Z y) := by
  unfold include_fiber_field
  rw [Equiv.symm_apply_apply]

theorem include_fiber_field_vertical (Z : Y → V) (x : {x : X // P.f x = s}) :
    Global.D E B P.f x.val ((W) Z x) = 0 := by
  obtain ⟨y,rfl⟩ := (F).e.surjective x
  rw [include_fiber_field_at]
  exact (F).vertical P.smooth _ _

theorem include_fiber_field_exact (Z : Y → V)
    (hZ : ContMDiff IV ((IV).prod IV) ∞
      (fun y => (⟨y,Z y⟩ : TangentBundle IV Y))) :
    (W) Z ∈ exactDomain P g H s ↔
      ∃ h : C^∞⟮IV,Y;IR,ℝ⟯, ∀ y v, Global.D V ℝ h y v = -val (F).omega y ![Z y,v] := by
  have hi : ContMDiff IV IX ∞ (F).incl := (F).smooth
  have hs : SmoothTwo (F).omega := SmoothTwo.pull hi (connectionTwo_smooth g H)
  have e (y : Y) (v : V) :
      (F).contraction ((W) Z) y v = -val (F).omega y ![Z y,v] := by
    rw [SymplecticSlice.contraction_eval,include_fiber_field_at]
    unfold SymplecticSlice.omega
    rw [val_pull]
  constructor
  · rintro ⟨_,h,hd,he⟩
    have hh (y : Y) (v : V) : Global.D V ℝ h y v = -val (F).omega y ![Z y,v] := by
      rw [he,e]
    exact ⟨⟨h,smooth_contraction_primitive hs hZ hd hh⟩,hh⟩
  · rintro ⟨h,hh⟩
    refine ⟨include_fiber_field_vertical P g H s Z,h,h.mdifferentiable,?_⟩
    intro y
    exact ContinuousLinearMap.ext (fun v => (hh y v).trans (e y v).symm)

theorem include_fiber_field_representative (Z : Y → V)
    (hZ : ContMDiff IV ((IV).prod IV) ∞ (fun y => (⟨y,Z y⟩ : TangentBundle IV Y))) :
    ∃ A : (x : X) → TangentSpace IX x,
      (∀ x, P.f x = s → ContMDiffAt IX ((IX).prod IX) ∞
        (fun z => (⟨z,A z⟩ : TangentBundle IX X)) x) ∧
      FiberComoment.along P.f A s = (W) Z := by
  have h := (P.locallyTrivial s).choose_spec.choose_spec
  apply extend_in_chart P h.2 h.1 ((W) Z) (include_fiber_field_vertical P g H s Z)
  have hi : ContMDiff IV IX ∞ (F).incl := (F).smooth
  have ht := (hi.contMDiff_tangentMap (m := ∞) (by simp)).comp hZ
  apply ht.congr
  intro y
  exact congrArg (fun v : E => (⟨(F).incl y,v⟩ : TangentBundle IX X))
    (include_fiber_field_at P g H s Z y)

/-- Every smooth ambient representative of a vertical field gives an
ordinary smooth vector field on the model fiber. -/
theorem read_fiber_field (A : (x : X) → TangentSpace IX x)
    (ha : ∀ x, P.f x = s → ContMDiffAt IX ((IX).prod IX) ∞
      (fun z => (⟨z,A z⟩ : TangentBundle IX X)) x)
    (hv : ∀ x, Global.D E B P.f x.val (FiberComoment.along P.f A s x) = 0) :
    ∃ Z : Y → V, ContMDiff IV ((IV).prod IV) ∞ (fun y => (⟨y,Z y⟩ : TangentBundle IV Y)) ∧
      FiberComoment.along P.f A s = (W) Z := by
  let e := (P.locallyTrivial s).choose_spec.choose
  have h := (P.locallyTrivial s).choose_spec.choose_spec
  let b (x : X) := (e x).2
  have hi : ContMDiff IV IX ∞ (F).incl := (F).smooth
  have hb (y : Y) : ContMDiffAt IX IV ∞ b ((F).incl y) :=
    (RelativeCover.smooth_second h.2).contMDiffAt (e.open_source.mem_nhds
      (e.map_target (RealFiber.in_target P h.2 h.1 y)))
  have he (y : Y) : b ((F).incl y) = y := (F).e.symm_apply_apply y
  let Z (y : Y) : V := Global.D E V b ((F).incl y) (A ((F).incl y))
  refine ⟨Z,?_,?_⟩
  · intro y
    have ht := (hb y).contMDiffAt_tangentMap
      (X := ⟨(F).incl y,A ((F).incl y)⟩) (m := ∞) (by simp)
    apply ((ht.comp (f := fun z => (⟨z,A z⟩ : TangentBundle IX X)) ((F).incl y) (ha _ ((F).projects y))).comp y (hi y)).congr_of_eventuallyEq
    filter_upwards with z
    exact congrArg (fun w => (⟨w,Z z⟩ : TangentBundle IV Y)) (he z).symm
  · funext x
    obtain ⟨y,rfl⟩ := (F).e.surjective x
    rw [include_fiber_field_at]
    let L := RealFiber.vertical P h.2 h.1 y
    obtain ⟨w,hw⟩ := L.surjective ⟨A ((F).incl y),hv ((F).e y)⟩
    have hw' : Global.D V E (F).incl y w = A ((F).incl y) :=
      congrArg Subtype.val hw
    have hd := mfderiv_comp y ((hb y).mdifferentiableAt (by simp))
      ((hi y).mdifferentiableAt (by simp))
    rw [show b ∘ (F).incl = id from funext he,mfderiv_id] at hd
    have hz : Z y = w := by
      unfold Z
      rw [← hw']
      exact DFunLike.congr_fun hd.symm w
    rw [hz]
    exact hw'.symm

end Slice

/-- The full domain tested solely on smooth vector fields on the fibers,
with the symplectic structure induced by the given vertical metric. -/
def IntrinsicHamiltonianDomain : Prop :=
  ∀ s (Z : Y → V), ContMDiff IV ((IV).prod IV) ∞
    (fun y => (⟨y,Z y⟩ : TangentBundle IV Y)) →
    (include_fiber_field P g H s Z ∈ m.space s ↔
      ∃ h : C^∞⟮IV,Y;IR,ℝ⟯, ∀ y v,
        Global.D V ℝ h y v = -val (RealFiber.slice P g H s).omega y ![Z y,v])

theorem intrinsic_domain_iff :
    IntrinsicHamiltonianDomain P g H m ↔ SmoothHamiltonianDomain P g H m := by
  constructor
  · intro h s A ha
    have hh (hv : ∀ x, Global.D E B P.f x.val (FiberComoment.along P.f A s x) = 0) :
        FiberComoment.along P.f A s ∈ m.space s ↔
          FiberComoment.along P.f A s ∈ exactDomain P g H s := by
      obtain ⟨Z,hZ,e⟩ := read_fiber_field P g H s A ha hv
      rw [e,include_fiber_field_exact P g H s Z hZ]
      exact h s Z hZ
    exact ⟨fun h => (hh (m.vertical _ _ h)).mp h,fun h => (hh h.1).mpr h⟩
  · intro h s Z hZ
    obtain ⟨A,ha,e⟩ := include_fiber_field_representative P g H s Z hZ
    rw [← include_fiber_field_exact P g H s Z hZ,← e]
    exact h s A ha

end Graphs.Hamiltonian
namespace Subfibrations.Cartesian
open Graphs Graphs.Hamiltonian Coupling.Global
open NzLean.RelativelyKahlerFibrations.Definition42

universe a

variable {D : Type u} {M : Type a} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [FiniteDimensional ℂ D] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace D M] [IsManifold 𝓘(ℂ,D) 1 M]
  (p : M → S) (hp : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,B) ∞ p)

local instance intrinsicBaseModelRank : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D
local instance intrinsicBaseReal : IsManifold 𝓘(ℝ,D) ∞ M := Graphs.realBaseSmooth D M

local notation "Q" => bundle P p hp

variable (g : FiberwiseKahlerMetric P) (H : RealConnection B V P.f)
    (m : FiberComoment B V P.f)

local notation "μ" => comoment P p m hp
local notation "L" => connection P p hp H
local notation "g₁" => metric P p hp g

/-- Base change preserves the full Hamiltonian domain intrinsically,
without hypotheses on differential rank or compactness of the fibers. -/
theorem pull_intrinsic_domain (hex : IntrinsicHamiltonianDomain P g H m) :
    letI := atlas P p hp
    letI := manifold P p hp
    IntrinsicHamiltonianDomain Q g₁ L μ := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  exact (intrinsic_domain_iff Q g₁ L μ).mpr
    (pull_smooth_domain P p hp g H m ((intrinsic_domain_iff P g H m).mp hex))

end Subfibrations.Cartesian
end NonlinearBKNMorphism
