import NonlinearBKNMorphism.Geometry.Subfibrations.GeneralDolbeault
import NonlinearBKNMorphism.Geometry.Subfibrations.FrameCovariance

/-! Constant fiber translations of the immersion inside one adapted
product chart. Their derivatives recover the actual vertical frames
and the change of coordinates for the given tangent spaces. -/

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

open Linearization Linearization.Curved Graphs Variation
open NonlinearHodge.PaperGeometry.LocalDolbeault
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

namespace FamilyChart
variable (a : FamilyChart F R) (C : ProductChart P G) {y : R}


variable {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedSpace ℂ H]
    [IsScalarTower ℝ ℂ H] (L : ProductChart P H) {q : R × G}
local notation "IQ" => 𝓘(ℝ,R × G)

omit [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ R]

def translated (q : R × G) : B × G :=
  ((C.c (F.u (a.c.symm q.1))).1, a.fiber C q.1 + q.2)

def vary (q : R × G) : X := C.c.symm (a.translated C q)

def tube : Set (R × G) :=
  {q | q.1 ∈ a.domain C ∧ a.translated C q ∈ C.c.target}

def changed (q : R × G) : H := L.g (a.vary C q)

abbrev velocity (q : R × G) := Coupling.Global.D (R × G) (B × V) (a.vary C) q

section
omit [IsScalarTower ℝ ℂ G] [IsScalarTower ℝ ℂ H]

theorem center (hy : y ∈ a.domain C) :
    (y,0) ∈ a.tube C ∧ a.vary C (y,0) = F.u (a.c.symm y) := by
  have he : a.translated C (y,0) = C.c (F.u (a.c.symm y)) := Prod.ext rfl (add_zero _)
  exact ⟨⟨hy,he.symm ▸ C.c.map_source hy.2⟩,by rw [vary,he,C.c.left_inv hy.2]⟩

theorem translated_smooth (hy : q.1 ∈ a.domain C) :
    ContDiffAt ℝ ∞ (a.translated C) q := by
  have hd : ContDiffAt ℝ ∞ (C.c ∘ F.u ∘ a.c.symm) q.1 :=
    contMDiffAt_iff_contDiffAt.mp
      ((C.chartAt hy.2).comp q.1 ((F.smooth _).comp q.1 (a.inv hy.1)))
  exact (hd.fst.comp q contDiffAt_fst).prodMk
    (((a.smooth_fiber C hy).comp q contDiffAt_fst).add contDiffAt_snd)

theorem tube_near (hq : q ∈ a.tube C) : ∀ᶠ r in 𝓝 q, r ∈ a.tube C :=
  (continuous_fst.continuousAt.eventually ((a.open_domain C).eventually_mem hq.1)).and
    ((a.translated_smooth C hq.1).continuousAt.eventually (C.c.open_target.eventually_mem hq.2))

theorem vary_smooth (hq : q ∈ a.tube C) : ContMDiffAt IQ IX ∞ (a.vary C) q :=
  (C.invAt hq.2).comp q (a.translated_smooth C hq.1).contMDiffAt

theorem vary_base (hq : q ∈ a.tube C) :
    P.f (a.vary C q) = P.f (F.u (a.c.symm q.1)) := by
  refine (C.projection hq.2).trans ?_
  change C.d.symm (C.c (F.u (a.c.symm q.1))).1 = _
  rw [(C.over _ hq.1.2).2,C.d.left_inv (C.over _ hq.1.2).1]

theorem vary_fiber (hq : q ∈ a.tube C) :
    C.g (a.vary C q) = a.fiber C q.1 + q.2 :=
  congrArg Prod.snd (C.c.right_inv hq.2)

theorem changed_smooth (hq : q ∈ a.tube C) (hl : a.vary C q ∈ L.c.source) :
    ContDiffAt ℝ ∞ (a.changed C L) q := by
  have h := (L.fiberAt hl).comp q (a.vary_smooth C hq)
  exact contMDiffAt_iff_contDiffAt.mp h

theorem changed_D (hq : q ∈ a.tube C) (hl : a.vary C q ∈ L.c.source) (v : R × G) :
    fderiv ℝ (a.changed C L) q v =
      fiberComponentD B V L.g (a.vary C q) (a.velocity C q v) := by
  have h := mfderiv_comp q ((L.fiberAt hl).mdifferentiableAt (by simp))
    ((a.vary_smooth C hq).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h
  exact DFunLike.congr_fun h v

theorem velocity_base (hq : q ∈ a.tube C) (v : R × G) :
    bundleD (B := B) (V := V) P.f (a.vary C q) (a.velocity C q v) =
      F.π (a.c.symm q.1) (a.back q.1 v.1) := by
  have he : P.f ∘ a.vary C =ᶠ[𝓝 q] ((P.f ∘ F.u) ∘ a.c.symm) ∘ Prod.fst :=
    (a.tube_near C hq).mono fun _ h => a.vary_base C h
  have df := (a.inv hq.1.1).mdifferentiableAt (by simp)
  have dp := ((P.smooth.comp F.smooth) (a.c.symm q.1)).mdifferentiableAt (by simp)
  have ht : MDifferentiableAt IQ IR Prod.fst q :=
    mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_fst
  have h := he.mfderiv_eq (I := IQ) (I' := IB)
  rw [mfderiv_comp _ ((P.smooth _).mdifferentiableAt (by simp))
    ((a.vary_smooth C hq).mdifferentiableAt (by simp)),mfderiv_comp _ (dp.comp _ df) ht,
    mfderiv_comp _ dp df,mfderiv_eq_fderiv,hasFDerivAt_fst.fderiv] at h
  rw [F.projection]
  exact DFunLike.congr_fun h v

theorem velocity_fiber (hq : q ∈ a.tube C) (v : R × G) :
    fiberComponentD B V C.g (a.vary C q) (a.velocity C q v) =
      fderiv ℝ (a.fiber C) q.1 v.1 + v.2 := by
  have he : a.changed C C =ᶠ[𝓝 q] fun r => a.fiber C r.1 + r.2 :=
    (a.tube_near C hq).mono fun _ h => a.vary_fiber C h
  have hu := ((a.smooth_fiber C hq.1).differentiableAt (by simp)).hasFDerivAt
  have hd := (hu.comp q hasFDerivAt_fst).add hasFDerivAt_snd
  rw [← a.changed_D C C hq (C.c.map_target hq.2)]
  exact DFunLike.congr_fun (he.fderiv_eq.trans hd.fderiv) v

end

/-- The derivative in the translation parameter is the complex-linear
transition between the two actual frames at every nearby point. -/
theorem matrix_frame (hq : q ∈ a.tube C) (hl : a.vary C q ∈ L.c.source)
    (z : G) : matrix (a.changed C L) q.1 q.2 z =
      L.frame hl ((C.frame (C.c.map_target hq.2)).symm z) := by
  have h₀ : bundleD (B := B) (V := V) P.f (a.vary C q)
      (a.velocity C q (0,z)) = 0 := by
    rw [a.velocity_base C hq]
    simp
  let v : verticalSpace B V P.f (a.vary C q) := ⟨a.velocity C q (0,z),h₀⟩
  have hv : C.frame (C.c.map_target hq.2) (graph10 P _ v) = z := by
    exact (C.coordinate_graph (C.c.map_target hq.2) v).trans
      ((a.velocity_fiber C hq (0,z)).trans (by simp))
  have h := (C.frame (C.c.map_target hq.2)).symm_apply_eq.mpr hv.symm
  rw [h]
  exact (a.changed_D C L hq hl (0,z)).trans (L.coordinate_graph hl v).symm

end FamilyChart
end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
