import NonlinearBKNMorphism.Geometry.Subfibrations.DolbeaultSource
import NonlinearBKNMorphism.Geometry.Subfibrations.RealDolbeaultFrame

/-!
The adapted coordinate matrix is the derivative of the given immersion
in the actual vertical frame. In particular both the full rank condition
and the local pseudo-holomorphicity equation are consequences of the
geometric hypotheses.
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
open NonlinearHodge.PaperGeometry.LocalDolbeault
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


variable {F : ImmersedFamily (dolbeaultJ P D) (B × W) T}
    {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]
    [IsScalarTower ℝ ℂ G]

namespace SourceChart
variable (a : SourceChart F) (C : ProductChart P G) {y : B × W}

local notation "p" => ContinuousLinearMap.fst ℂ B W

abbrev fiber (y : R) : G := C.g (F.u (a.c.symm y))

abbrev domain : Set (B × W) := a.c.target ∩
  a.c.symm ⁻¹' (F.u ⁻¹' C.c.source)

omit [IsScalarTower ℝ ℂ W] [IsScalarTower ℝ ℂ G] in
theorem open_domain : IsOpen (a.domain C) :=
  a.c.isOpen_inter_preimage_symm (C.c.open_source.preimage F.smooth.continuous)

omit [IsScalarTower ℝ ℂ W] [IsScalarTower ℝ ℂ G] in
theorem smooth_fiber (hy : y ∈ a.domain C) : ContDiffAt ℝ ∞ (a.fiber C) y := by
  have h := (C.fiberAt hy.2).comp y ((F.smooth _).comp y (a.inv hy.1))
  exact contMDiffAt_iff_contDiffAt.mp h

omit [IsScalarTower ℝ ℂ W] [IsScalarTower ℝ ℂ G] in
theorem fiber_deriv (hy : y ∈ a.domain C) (v : R) :
    fderiv ℝ (a.fiber C) y v =
      fiberComponentD B V C.g (F.u (a.c.symm y)) (F.du _ (a.back y v)) := by
  have he := mfderiv_comp y ((C.fiberAt hy.2).mdifferentiableAt (by simp))
    (((F.smooth _).mdifferentiableAt (by simp)).comp y ((a.inv hy.1).mdifferentiableAt (by simp)))
  rw [mfderiv_eq_fderiv,mfderiv_comp _ ((F.smooth _).mdifferentiableAt (by simp))
    ((a.inv hy.1).mdifferentiableAt (by simp))] at he
  exact DFunLike.congr_fun he v

omit [IsScalarTower ℝ ℂ W] [IsScalarTower ℝ ℂ G] in
theorem vertical_I (hy : y ∈ a.domain C) (v : R) (hv : p v = 0) :
    fderiv ℝ (a.fiber C) y (Complex.I • v) = Complex.I • fderiv ℝ (a.fiber C) y v := by
  have h := (a.vertical hy.1 v).mpr hv
  let u : verticalSpace B V P.f (F.u (a.c.symm y)) :=
    ⟨F.du _ (a.back y v),(F.project _ _).trans h⟩
  rw [a.fiber_deriv C hy,a.fiber_deriv C hy,a.back_I hy.1]
  have he : F.du (a.c.symm y) (Complex.I • a.back y v) = (P.J _ u).val :=
    (F.hol _ _ h).trans ((dolbeaultJ P D).vertical _ u)
  rw [he]
  exact C.cr _ hy.2 u

omit [IsScalarTower ℝ ℂ G] in
theorem matrix_injective (hy : y ∈ a.domain C) :
    Function.Injective (verticalMatrix p (a.fiber C) y) := by
  intro v w he
  change fderiv ℝ (a.fiber C) y v.val = fderiv ℝ (a.fiber C) y w.val at he
  rw [a.fiber_deriv C hy,a.fiber_deriv C hy] at he
  let r (b : (p).ker) : verticalSpace B V P.f (F.u (a.c.symm y)) :=
    ⟨F.du _ (a.back y b.val),(F.project _ _).trans ((a.vertical hy.1 b.val).mpr b.property)⟩
  have he' : r v = r w := C.fiber_injective hy.2 he
  exact Subtype.ext ((a.right hy.1).injective (F.injective _ (congrArg Subtype.val he')))

theorem frame_tangent (hy : y ∈ a.domain C) (z : P.T10 (F.u (a.c.symm y))) :
    z ∈ F.tangent10 (a.c.symm y) ↔ C.frame hy.2 z ∈ (verticalMatrix p (a.fiber C) y).range := by
  have h (v : (p).ker) : ∃ b : (F.π (a.c.symm y)).ker,
      b.val = a.back y v.val ∧
      C.frame hy.2 (F.vertical10 _ b) = verticalMatrix p (a.fiber C) y v := by
    let b : (F.π (a.c.symm y)).ker :=
      ⟨a.back y v.val,(a.vertical hy.1 v.val).mpr v.property⟩
    refine ⟨b,rfl,?_⟩
    rw [C.frame_read]
    exact (C.coordinate_graph hy.2 ⟨F.du _ b.val,(F.project _ _).trans b.property⟩).trans
      (a.fiber_deriv C hy v.val).symm
  constructor
  · rintro ⟨b,rfl⟩
    obtain ⟨v,hv⟩ := (a.left hy.1).surjective b.val
    have h0 : p v = 0 := (a.vertical hy.1 v).mp (by rw [hv]; exact b.property)
    obtain ⟨b',hb',he⟩ := h ⟨v,h0⟩
    have he' : b' = b := Subtype.ext (hb'.trans hv)
    exact ⟨⟨v,h0⟩,by rw [he'] at he; exact he.symm⟩
  · rintro ⟨v,hv⟩
    obtain ⟨b,_,he⟩ := h v
    exact ⟨b,(C.frame hy.2).injective (he.trans hv)⟩

omit [IsScalarTower ℝ ℂ W] [IsScalarTower ℝ ℂ G] in
theorem pseudo (hu : ∀ x v, F.du x (Complex.I • v) = (dolbeaultJ P D).J (F.u x) (F.du x v))
    (hy : y ∈ a.domain C) (w : R) :
    delta false (a.fiber C) y w = Relative.gamma D C a.s w.1 (y.1,a.fiber C y) := by
  have h := a.maps _ (a.c.map_target hy.1)
  have he : bundleD (B := B) (V := V) P.f (F.u (a.c.symm y)) (F.du _ (a.back y w)) =
      Linearization.baseD (chartAt B a.s).symm (chartAt B a.s (P.f (F.u (a.c.symm y)))) w.1 := by
    rw [F.project,a.project hy.1,a.base hy.1]
  have hg := Relative.gamma_apply D C a.s hy.2 h w.1 _ he
  rw [a.base hy.1] at hg
  unfold delta
  rw [a.fiber_deriv C hy,a.fiber_deriv C hy,a.back_I hy.1,hu]
  exact hg.symm

end SourceChart
end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
