import NonlinearBKNMorphism.Geometry.Subfibrations.GeneralProjection
import NonlinearBKNMorphism.Geometry.Subfibrations.DolbeaultStability

/-!
Local product coordinates for a family modeled on an arbitrary complex E.
The manifold structure, the immersion and its tangent image are unchanged.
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

variable (F : ImmersedFamily (dolbeaultJ P D) E T)

structure FamilyChart (R : Type u) [NormedAddCommGroup R] [NormedSpace ℝ R]
    [NormedSpace ℂ R] where
  p : R →L[ℂ] B
  s : S
  c : OpenPartialHomeomorph T R
  forward : ContMDiffOn IE 𝓘(ℝ,R) ∞ c c.source
  inverse : ContMDiffOn 𝓘(ℝ,R) IE ∞ c.symm c.target
  maps : ∀ t ∈ c.source, P.f (F.u t) ∈ (chartAt B s).source
  projects : ∀ t ∈ c.source, p (c t) = chartAt B s (P.f (F.u t))
  cr : ∀ t ∈ c.source, ∀ w, Coupling.Global.D E R c t (Complex.I • w) =
    Complex.I • Coupling.Global.D E R c t w

/-- The source chart is a consequence of the existing submersion data. -/
theorem family_chart [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 T] (x : T) :
    ∃ A : F.FamilyChart (B × RankModel ℂ (Module.finrank ℂ E - Module.finrank ℂ B)), x ∈ A.c.source := by
  have hd : ContMDiff IE IB ∞ (P.f ∘ F.u) := P.smooth.comp F.smooth
  have hl (t : T) (w : E) : Coupling.Global.D E B (P.f ∘ F.u) t (Complex.I • w) =
      Complex.I • Coupling.Global.D E B (P.f ∘ F.u) t w := by
    exact (F.projection t _).symm.trans
      ((map_smul (F.π t) Complex.I w).trans (congrArg (Complex.I • ·) (F.projection t _)))
  have ho (t : T) : Function.Surjective (Coupling.Global.D E B (P.f ∘ F.u) t) := by
    intro b
    obtain ⟨v,hv⟩ := F.onto t b
    exact ⟨v,(F.projection t _).symm.trans hv⟩
  obtain ⟨c,hx,hc,hi,hb,hp,hI⟩ := Coupling.Global.family_submersion_chart hd hl ho x
  exact ⟨⟨ContinuousLinearMap.fst ℂ B _,P.f (F.u x),c,hc,hi,hb,hp,hI⟩,hx⟩

variable {R : Type u} [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedSpace ℂ R]
    [IsScalarTower ℝ ℂ R]

local notation "IR" => 𝓘(ℝ,R)

namespace FamilyChart
omit [IsScalarTower ℝ ℂ E]
variable {F}
variable (a : FamilyChart F R) {y : R}

section
omit [IsScalarTower ℝ ℂ R]

/-- The inverse differential in real coordinates. -/
abbrev back (y : R) := Coupling.Global.D R E a.c.symm y

theorem inv (hy : y ∈ a.c.target) : ContMDiffAt IR IE ∞ a.c.symm y :=
  a.inverse.contMDiffAt (a.c.open_target.mem_nhds hy)

theorem chart (hy : y ∈ a.c.target) : ContMDiffAt IE IR ∞ a.c (a.c.symm y) :=
  a.forward.contMDiffAt (a.c.open_source.mem_nhds (a.c.map_target hy))

theorem left (hy : y ∈ a.c.target) :
    Function.LeftInverse (a.back y) (Coupling.Global.D E R a.c (a.c.symm y)) := by
  have he : a.c.symm ∘ a.c =ᶠ[𝓝 (a.c.symm y)] id :=
    (a.c.open_source.eventually_mem (a.c.map_target hy)).mono fun _ h => a.c.left_inv h
  have hd := he.mfderiv_eq (I := IE) (I' := IE)
  have hi : MDifferentiableAt IR IE a.c.symm (a.c (a.c.symm y)) := by
    rw [a.c.right_inv hy]
    exact (a.inv hy).mdifferentiableAt (by simp)
  rw [mfderiv_comp _ hi ((a.chart hy).mdifferentiableAt (by simp)),mfderiv_id] at hd
  change (Coupling.Global.D R E a.c.symm (a.c (a.c.symm y))).comp
    (Coupling.Global.D E R a.c (a.c.symm y)) = ContinuousLinearMap.id ℝ E at hd
  rw [a.c.right_inv hy] at hd
  exact fun v => DFunLike.congr_fun hd v

theorem right (hy : y ∈ a.c.target) :
    Function.LeftInverse (Coupling.Global.D E R a.c (a.c.symm y)) (a.back y) := by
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
    chartAt B a.s (P.f (F.u (a.c.symm y))) = (a.p y) := by
  rw [← a.projects _ (a.c.map_target hy),a.c.right_inv hy]

theorem base_inv (hy : y ∈ a.c.target) :
    P.f (F.u (a.c.symm y)) = (chartAt B a.s).symm (a.p y) := by
  exact ((chartAt B a.s).left_inv (a.maps _ (a.c.map_target hy))).symm.trans
    (congrArg (chartAt B a.s).symm (a.base hy))



theorem base_target (hy : y ∈ a.c.target) : (a.p y) ∈ (chartAt B a.s).target := by
  rw [← a.base hy]
  exact (chartAt B a.s).map_source (a.maps _ (a.c.map_target hy))

end

local instance baseReal : IsManifold IB ∞ S := Graphs.realBaseSmooth B S

theorem project (hy : y ∈ a.c.target) (v : R) :
    F.π (a.c.symm y) (a.back y v) = Linearization.baseD (chartAt B a.s).symm (a.p y) (a.p v) := by
  have he : (P.f ∘ F.u) ∘ a.c.symm =ᶠ[𝓝 y] (chartAt B a.s).symm ∘ (a.p.restrictScalars ℝ) :=
    (a.c.open_target.eventually_mem hy).mono fun _ h => a.base_inv h
  have hd := he.mfderiv_eq (I := IR) (I' := IB)
  have hf : MDifferentiableAt IR IB (a.p.restrictScalars ℝ) y :=
    mdifferentiableAt_iff_differentiableAt.mpr (a.p.restrictScalars ℝ).differentiableAt
  have h₁ : MDifferentiableAt IB IB (chartAt B a.s).symm ((a.p.restrictScalars ℝ) y) :=
    (mdifferentiable_chart _).symm.mdifferentiableAt (a.base_target hy)
  rw [mfderiv_comp _ ((P.smooth.comp F.smooth _).mdifferentiableAt (by simp))
      ((a.inv hy).mdifferentiableAt (by simp)),mfderiv_comp _ h₁ hf,
    mfderiv_eq_fderiv,(a.p.restrictScalars ℝ).fderiv] at hd
  rw [F.projection]
  exact DFunLike.congr_fun hd v

theorem vertical (hy : y ∈ a.c.target) (v : R) :
    F.π (a.c.symm y) (a.back y v) = 0 ↔ (a.p v) = 0 := by
  let e := chartAt B a.s
  have ht := a.base_target hy
  have he : e ∘ e.symm =ᶠ[𝓝 (a.p y)] id :=
    (e.open_target.eventually_mem ht).mono fun _ hz => e.right_inv hz
  have hd := he.mfderiv_eq (I := IB) (I' := IB)
  have hc : MDifferentiableAt IB IB e (e.symm (a.p y)) :=
    (mdifferentiable_chart _).mdifferentiableAt (e.map_target ht)
  have hi : MDifferentiableAt IB IB e.symm (a.p y) :=
    (mdifferentiable_chart _).symm.mdifferentiableAt ht
  rw [mfderiv_comp _ hc hi,mfderiv_id] at hd
  have hinj : Function.LeftInverse (Coupling.Global.D B B e (e.symm (a.p y)))
      (Linearization.baseD e.symm (a.p y)) := fun b => DFunLike.congr_fun hd b
  rw [a.project hy,map_eq_zero_iff _ hinj.injective]

end FamilyChart
end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
