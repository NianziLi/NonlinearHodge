import NonlinearBKNMorphism.Geometry.Subfibrations.DolbeaultCoefficient
import NonlinearBKNMorphism.Geometry.Subfibrations.RelativeNormal

/-!
Source charts compatible with the actual immersed-family projection.
The inverse derivatives are complex-linear and identify the vertical
directions of the product chart with the kernel of the given projection.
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

universe u v w z t
variable {B V W : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  [IsScalarTower ℝ ℂ W] {P : ComplexFiberBundleOver B V X S Y}

local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)

variable {T : Type t} [TopologicalSpace T] [ChartedSpace (B × W) T]
    {D : QuotientDbar P}

local notation "R" => B × W
local notation "IR" => 𝓘(ℝ,B × W)

namespace ImmersedFamily


variable (F : ImmersedFamily (dolbeaultJ P D) (B × W) T)

structure SourceChart where
  s : S
  c : OpenPartialHomeomorph T (B × W)
  forward : ContMDiffOn IR IR ∞ c c.source
  inverse : ContMDiffOn IR IR ∞ c.symm c.target
  maps : ∀ t ∈ c.source, P.f (F.u t) ∈ (chartAt B s).source
  projects : ∀ t ∈ c.source, (c t).1 = chartAt B s (P.f (F.u t))
  cr : ∀ t ∈ c.source, ∀ w, Coupling.Global.D R R c t (Complex.I • w) =
    Complex.I • Coupling.Global.D R R c t w

/-- The source chart is a consequence of the existing submersion data. -/
theorem source_chart [FiniteDimensional ℂ W] [IsManifold 𝓘(ℂ,B × W) 1 T] (x : T) :
    ∃ A : F.SourceChart, x ∈ A.c.source := by
  have hd : ContMDiff IR IB ∞ (P.f ∘ F.u) := P.smooth.comp F.smooth
  have hl (t : T) (w : R) : Coupling.Global.D R B (P.f ∘ F.u) t (Complex.I • w) =
      Complex.I • Coupling.Global.D R B (P.f ∘ F.u) t w := by
    exact (F.projection t _).symm.trans
      ((map_smul (F.π t) Complex.I w).trans (congrArg (Complex.I • ·) (F.projection t _)))
  have ho (t : T) : Function.Surjective (Coupling.Global.D R B (P.f ∘ F.u) t) := by
    intro b
    obtain ⟨v,hv⟩ := F.onto t b
    exact ⟨v,(F.projection t _).symm.trans hv⟩
  obtain ⟨c,hx,hc,hi,hb,hp,hI⟩ := Coupling.Global.complex_submersion_chart hd hl ho x
  exact ⟨⟨P.f (F.u x),c,hc,hi,hb,hp,hI⟩,hx⟩

namespace SourceChart

omit [IsScalarTower ℝ ℂ W]
variable {F}
variable (a : SourceChart F) {y : B × W}

/-- The inverse differential in real coordinates. -/
abbrev back (y : R) := Coupling.Global.D R R a.c.symm y

theorem inv (hy : y ∈ a.c.target) : ContMDiffAt IR IR ∞ a.c.symm y :=
  a.inverse.contMDiffAt (a.c.open_target.mem_nhds hy)

theorem chart (hy : y ∈ a.c.target) : ContMDiffAt IR IR ∞ a.c (a.c.symm y) :=
  a.forward.contMDiffAt (a.c.open_source.mem_nhds (a.c.map_target hy))

theorem left (hy : y ∈ a.c.target) :
    Function.LeftInverse (a.back y) (Coupling.Global.D R R a.c (a.c.symm y)) := by
  have he : a.c.symm ∘ a.c =ᶠ[𝓝 (a.c.symm y)] id :=
    (a.c.open_source.eventually_mem (a.c.map_target hy)).mono fun _ h => a.c.left_inv h
  have hd := he.mfderiv_eq (I := IR) (I' := IR)
  have hi : MDifferentiableAt IR IR a.c.symm (a.c (a.c.symm y)) := by
    rw [a.c.right_inv hy]
    exact (a.inv hy).mdifferentiableAt (by simp)
  rw [mfderiv_comp _ hi ((a.chart hy).mdifferentiableAt (by simp)),mfderiv_id] at hd
  change (Coupling.Global.D R R a.c.symm (a.c (a.c.symm y))).comp
    (Coupling.Global.D R R a.c (a.c.symm y)) = ContinuousLinearMap.id ℝ R at hd
  rw [a.c.right_inv hy] at hd
  exact fun v => DFunLike.congr_fun hd v

theorem right (hy : y ∈ a.c.target) :
    Function.LeftInverse (Coupling.Global.D R R a.c (a.c.symm y)) (a.back y) := by
  have he : a.c ∘ a.c.symm =ᶠ[𝓝 y] id :=
    (a.c.open_target.eventually_mem hy).mono fun _ h => a.c.right_inv h
  have hd := he.mfderiv_eq (I := IR) (I' := IR)
  rw [mfderiv_comp _ ((a.chart hy).mdifferentiableAt (by simp))
    ((a.inv hy).mdifferentiableAt (by simp)),mfderiv_id] at hd
  exact fun v => DFunLike.congr_fun hd v

theorem back_I (hy : y ∈ a.c.target) (v : R) :
    a.back y (Complex.I • v) = Complex.I • a.back y v := by
  apply (a.left hy).injective
  rw [a.cr _ (a.c.map_target hy),a.right hy,a.right hy]

theorem base (hy : y ∈ a.c.target) :
    chartAt B a.s (P.f (F.u (a.c.symm y))) = y.1 := by
  rw [← a.projects _ (a.c.map_target hy),a.c.right_inv hy]

theorem base_inv (hy : y ∈ a.c.target) :
    P.f (F.u (a.c.symm y)) = (chartAt B a.s).symm y.1 := by
  exact ((chartAt B a.s).left_inv (a.maps _ (a.c.map_target hy))).symm.trans
    (congrArg (chartAt B a.s).symm (a.base hy))

local instance baseReal : IsManifold IB ∞ S := Graphs.realBaseSmooth B S

theorem base_target (hy : y ∈ a.c.target) : y.1 ∈ (chartAt B a.s).target := by
  rw [← a.base hy]
  exact (chartAt B a.s).map_source (a.maps _ (a.c.map_target hy))

theorem project (hy : y ∈ a.c.target) (v : R) :
    F.π (a.c.symm y) (a.back y v) = Linearization.baseD (chartAt B a.s).symm y.1 v.1 := by
  have he : (P.f ∘ F.u) ∘ a.c.symm =ᶠ[𝓝 y] (chartAt B a.s).symm ∘ Prod.fst :=
    (a.c.open_target.eventually_mem hy).mono fun _ h => a.base_inv h
  have hd := he.mfderiv_eq (I := IR) (I' := IB)
  have hf : MDifferentiableAt IR IB Prod.fst y :=
    mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_fst
  have h₁ : MDifferentiableAt IB IB (chartAt B a.s).symm y.1 :=
    (mdifferentiable_chart _).symm.mdifferentiableAt (a.base_target hy)
  rw [mfderiv_comp _ ((P.smooth.comp F.smooth _).mdifferentiableAt (by simp))
      ((a.inv hy).mdifferentiableAt (by simp)),mfderiv_comp _ h₁ hf,
    mfderiv_eq_fderiv,hasFDerivAt_fst.fderiv] at hd
  rw [F.projection]
  exact DFunLike.congr_fun hd v

theorem vertical (hy : y ∈ a.c.target) (v : R) :
    F.π (a.c.symm y) (a.back y v) = 0 ↔ v.1 = 0 := by
  let e := chartAt B a.s
  have ht := a.base_target hy
  have he : e ∘ e.symm =ᶠ[𝓝 y.1] id :=
    (e.open_target.eventually_mem ht).mono fun _ hz => e.right_inv hz
  have hd := he.mfderiv_eq (I := IB) (I' := IB)
  have hc : MDifferentiableAt IB IB e (e.symm y.1) :=
    (mdifferentiable_chart _).mdifferentiableAt (e.map_target ht)
  have hi : MDifferentiableAt IB IB e.symm y.1 :=
    (mdifferentiable_chart _).symm.mdifferentiableAt ht
  rw [mfderiv_comp _ hc hi,mfderiv_id] at hd
  have hinj : Function.LeftInverse (Coupling.Global.D B B e (e.symm y.1))
      (Linearization.baseD e.symm y.1) := fun b => DFunLike.congr_fun hd b
  rw [a.project hy,map_eq_zero_iff _ hinj.injective]

end SourceChart
end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
